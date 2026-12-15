# Public evidence reviewed on 2026-12-15

The [catalog](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0201-0300.md#JSP-000300) records Open, Lean proof No and Eligible to claim No. The pilot list omits JSP-000300. The [contribution rules](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/CONTRIBUTING.md) require a complete proof, the underlying mathematical evidence, an original account-owned proof repository and full commit on a named branch, statement and proof locations, authorship, build and axiom evidence. A PR updates the catalog only. Claiming and identity verification are separate later actions. No award eligibility or priority is inferred.

GitHub API search of open and closed PRs for JSP-000300 returned five matches, all closed. Four have that ID in the title.

* [5159](https://github.com/TheJustinSunPrize/awards/pull/5159) and [4282](https://github.com/TheJustinSunPrize/awards/pull/4282) cite Erdős 300, a different question.
* [3549](https://github.com/TheJustinSunPrize/awards/pull/3549/files) checks small primes and arithmetic examples. The diff contains no proof of triple exclusion.
* [503](https://github.com/TheJustinSunPrize/awards/pull/503) treats consecutive pairs and quadruples.
* [5137](https://github.com/TheJustinSunPrize/awards/pull/5137) concerns JSP-000301.

The [problem](https://www.erdosproblems.com/364) and [forum](https://www.erdosproblems.com/forum/thread/364) link OpenAI's claimed proof. OpenAI math HEAD matched d8a83e95. The [release notes](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) delimit coverage. The [FC reference update](https://github.com/google-deepmind/formal-conjectures/pull/10590) and [conditional finiteness](https://github.com/google-deepmind/formal-conjectures/pull/10608) do not settle the original theorem.

The spacing statements of [saasom](https://github.com/saasom/erdos-364-strong/tree/9d0eea7150116e210e850d5c478753b052758e77) and [Hieu Le](https://github.com/hieu-lee/erdos-364/tree/fee9a634439529469da018e02df8761f6bd011a9) permit gaps of two below a threshold. [Optio](https://github.com/ibrahimmian36/Optio) gives a finite bound of 10^14, [an extension](https://github.com/sapunyangkut/erdos364-1e15-lean) claims 10^15. [Hughes](https://github.com/mathdiscoveries/erdos-mollin-walsh-powerful-triples) and [Loveday](https://github.com/CheyLoveday/erdos-364-shifted-squares) give structural restrictions. [Powerful progressions](https://github.com/hhaa0716/powerful-progressions) concerns spacing for length at least four. These scope assessments use the public statements and documentation. The projects were not rebuilt. Repository searches, forum text and PR metadata cannot exclude private work, unindexed work or later changes.

A second GitHub API check at 23:23 Singapore time returned the same five closed PRs for the catalog identifier and the same OpenAI math revision. See [query output](logs/competition-refresh.log). A fresh search also located the [kernel verification below 10^14](https://arxiv.org/abs/2609.25011). That finite statement leaves the required unbounded exclusion open.

The [16 December check](logs/competition-dec16.log) found the same five closed
PRs and the same awards and OpenAI revisions. The open [JSP-000141
submission](https://github.com/TheJustinSunPrize/awards/pull/5836) concerns
the product condition in Erdős 137. This project treats three individual
powerful integers. The evidence establishes no priority or eligibility.
