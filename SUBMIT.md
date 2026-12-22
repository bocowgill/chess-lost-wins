# Preparing a pinned registry entry

Suggested public repository `bocowgill/chess-lost-wins`.
Registry title **A sharp maximum of 2,247 consecutive lost wins in chess**.
The Comparator configuration is `comparator.json`.

1. The author confirmed review of this distinct result and responsibility
   as author and maintainer. See [Challenge.lean](Challenge.lean),
   the [research note](research-note.md), [novelty audit](novelty-audit.md),
   and [verification report](verification/REPORT.md).
2. The author authorized publication of the curated standalone source
   on GitHub. Preserve the proof hash manifest and exclude build caches
   and private state. Palomar submission requires separate authorization.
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
[verification/REPORT.md](verification/REPORT.md). Palomar intake authorization remains pending.
