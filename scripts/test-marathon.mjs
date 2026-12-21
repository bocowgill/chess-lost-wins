import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import vm from 'node:vm'
class Element {
  constructor(){this.children=[];this.attributes={};this.style={}}
  setAttribute(k,v){this.attributes[k]=v}
  append(x){this.children.push(x)}
  set textContent(x){this.label=x;this.children.length=0}
  get textContent(){return this.label}
}
const html=readFileSync(new URL('../examples/marathon.html',import.meta.url),'utf8')
const ui=Object.fromEntries([...html.matchAll(/id="([^"]+)"/g)].map(([,k])=>[k,new Element()]))
const document={getElementById:id=>ui[id],createElement:()=>new Element()}
const ctx=vm.createContext({document})
vm.runInContext(html.split('<script>')[1].split('</script>')[0],ctx)

function explore(label,small=false){
 assert.equal(ui.board.children.length,small?16:64)
 assert.equal(ui.board.children.filter(s=>!s.className.includes('dim')).length,16)
 for(const choice of [0,1]){
  for(let j=0;j<(choice===0?7:5);j++){
   assert.equal(ui.choices.children.length,j===3?2:1)
   ui.choices.children[j===3?choice:0].onclick()
  }
  assert.equal(ui.choices.children.length,0)
  assert.equal(ui.question.textContent,label+' mates in '+(choice===0?4:3)+'.')
  ui.back.onclick()
  assert.equal(ui.choices.children.length,1)
  ui.home.onclick()
  assert.equal(ui.moves.textContent,'')
 }
}
explore('White',true)
ui.full.onclick()
explore('White')
ui.dark.onclick()
explore('Black')
ui.long.onclick()
let t=2,resets=0
for(let i=0;i<=2247;i++){
 assert.equal(ui.slider.value,i)
 if(i&&t===149){resets++;t=0}
 else if(i)t++
 assert.equal(ui.clock.textContent,'Starting clock '+t+' / 150')
 explore(i%2?'Black':'White')
 if(i<2247)ui.skip.onclick()
}
assert.equal(resets,14)
assert.equal(t,149)
assert.equal(ui.end.disabled,true)
ui.slider.value=0;ui.slider.oninput()
ui.reset.onclick()
assert.equal(ui.slider.value,148)
ui.prev.onclick()
assert.equal(ui.slider.value,147)
ui.end.onclick()
assert.equal(ui.slider.value,2247)
console.log('Both replies at all 2,251 starting screens, undo, attack reset, slider and clock transitions passed')
