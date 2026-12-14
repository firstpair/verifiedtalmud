import VerifiedTalmud.Catalog
/-! 4:5:7. The first flag marks skipping within the same prophet (permitted, 4:5 above), the second staying within the measure Rebbi Aḥa gives. Both are needed. Rebbi Aḥa gives the passage about Jehoiada the High Priest as the example of how far one may skip. The JT Rebbi Aḥa is linked to rav-aha, whose aliases include רבי אחא. -/
namespace Talmud.HowFarOneMaySkipInTheProphet
open Catalog

def words : List String := ["עַד", "אֵיכָן.", "אָמַר", "רִבִּי", "אָחָא.", "כְּגוֹן", "פָּרָשַׁת", "יְהוֹיָדָע", "כֹּהֵן", "גָּדוֹל."]

abbrev maySkip (sameProphet withinMeasure : Bool) : Bool := sameProphet && withinMeasure
abbrev measureOf (p : Person) : Option Person := if p = «rav-aha» then some «yehoyada» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 2).take 3 = ["אָמַר", "רִבִּי", "אָחָא."]) else
  if p = «yehoyada» then decide ((words.drop 7).take 1 = ["יְהוֹיָדָע"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «yehoyada» = true ∧
     (words.drop 0).take 2 = ["עַד", "אֵיכָן."]) ∧
    (maySkip s w = true ↔ (s = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     inPassage «yehoyada» = true ∧
     (words.drop 5).take 5 = ["כְּגוֹן", "פָּרָשַׁת", "יְהוֹיָדָע", "כֹּהֵן", "גָּדוֹל."]) ∧
    (measureOf «rav-aha» = some «yehoyada») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HowFarOneMaySkipInTheProphet
