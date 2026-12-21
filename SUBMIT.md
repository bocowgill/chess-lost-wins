# Preparing a pinned registry entry

Suggested public repository `bocowgill/chess-lost-wins`.
Registry title **A sharp maximum of 2,247 consecutive lost wins in chess**.
The Comparator configuration is `comparator.json`.

1. The author reviews the exact theorem statements in [Challenge.lean](Challenge.lean),
   the [research note](research-note.md), [novelty audit](novelty-audit.md),
   and [verification report](verification/REPORT.md). Seek confirmation
   from the author for the author-reviewed status of this distinct result.
2. After authorization, publish the curated standalone source, including
   the explicit provenance and primary-source audit. Record the exact public commit SHA, preserve the proof hash
   manifest, and exclude build caches and private state.
3. Verify the current [contribution policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
   [toolchain minimum](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/toolchains.json)
   and [agent protocol](https://submit.palomar-registry.org/llms.txt).
   The observed minimum is v4.35.0-rc2. Lean 4.35.0 meets it, although it
   falls outside the guaranteed Challenge renderer window. The Challenge
   meets the hard line and byte limits and exceeds the preferred line count.
4. Run Palomar's full sandboxed mechanical preflight from a separate branch,
   for the exact public commit, configuration and truthful authorization
   relationship. Use the current pipeline pin and approved execution
   profile. Require its complete report and resolve errors before intake.
5. On explicit intake authorization, submit the exact repository, full
   commit SHA and configuration via the documented authenticated API
   flow. Monitor mechanical verification and retain the report. Keep
   all private authorization credentials and editorial review artifacts
   out of the public repository.
6. Present the private editorial review for the author's separate
   registration decision. A passing mechanical verification is distinct
   from editorial acceptance and public registration.

The complete local proof and metadata checks are recorded in
[verification/REPORT.md](verification/REPORT.md). The present scope is
local preparation and no GitHub or Palomar intake action has been taken.
