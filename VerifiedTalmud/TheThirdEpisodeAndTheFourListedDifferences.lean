import VerifiedTalmud.Catalog
/-! 1:8:1. Compare exception lists only. Offering denotes the sacrifice specified for the episode comparison. Separate leaving hair untended from shaving. The list records differences between quarantine and definitive status without assigning their timing. -/
namespace Talmud.TheThirdEpisodeAndTheFourListedDifferences
open Catalog

def words : List String := ["משנה:", "אֵין", "בֵּין", "זָב", "הָרוֹאֶה", "שְׁתֵּי", "רְאִיּוֹת", "לְרוֹאֶה", "שָׁלֹשׁ", "אֶלָּא", "קָרְבָּן.", "אֵין", "בֵּין", "מְצוֹרָע", "מוֹסְגָּר", "לִמְצוֹרָע", "מוּחְלָט", "אֶלָּא", "פְּרִיעָה", "וּפְרִימָה", "תִגְלַחַת", "וְצִפֳּרִים:"]

inductive Detail1116 where
  | offering | hair | clothing | shaving | birds | other
  deriving DecidableEq
open Detail1116
abbrev episode1116 (d : Detail1116) := d = offering
abbrev status1116 := [hair, clothing, shaving, birds]

theorem textualCase (d : Detail1116) :
    ((words.drop 1).take 10 = ["אֵין", "בֵּין", "זָב", "הָרוֹאֶה", "שְׁתֵּי", "רְאִיּוֹת", "לְרוֹאֶה", "שָׁלֹשׁ", "אֶלָּא", "קָרְבָּן."]) ∧
    (d ∈ status1116 → ¬ episode1116 d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> simp [status1116, episode1116]

theorem consequence  :
    ((words.drop 11).take 11 = ["אֵין", "בֵּין", "מְצוֹרָע", "מוֹסְגָּר", "לִמְצוֹרָע", "מוּחְלָט", "אֶלָּא", "פְּרִיעָה", "וּפְרִימָה", "תִגְלַחַת", "וְצִפֳּרִים:"]) ∧
    (status1116.length = 4 ∧ status1116.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThirdEpisodeAndTheFourListedDifferences
