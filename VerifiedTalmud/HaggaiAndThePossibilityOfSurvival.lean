import VerifiedTalmud.Catalog
/-! 7:3:3. When the possibility of miraculous survival is the only uncertainty, discounting it as an obstacle and treating it as an obstacle differ exactly while survival remains possible. Rabbi Ḥaggai permits remarriage. A refusal under this comparison requires both a live possibility of survival and a decision to treat that possibility as an obstacle. Permission alone does not establish a finding of death. -/
namespace Talmud.HaggaiAndThePossibilityOfSurvival
open Catalog

def words : List String := ["מָהוּ", "שֶׁתְּהֵא", "מוּתֶּרֶת", "לִינָּשֶׂא.", "רִבִּי", "חַגַּיי", "אָמַר.", "מוּתֶּרֶת", "לִינָּשֵׂא.", "רִבִּי", "יוֹסֵי.", "אֲסוּרָה", "לִינָּשֵׂא.", "אֲנִי", "אוֹמֵר.", "נַעֲשׂוּ", "לוֹ", "נִיסִּים", "וְחָיָה."]

def mayMarry (acceptsRisk survivalPossible : Bool) := acceptsRisk || !survivalPossible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 4).take 2 = ["רִבִּי", "חַגַּיי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 4).take 5 = ["רִבִּי", "חַגַּיי", "אָמַר.", "מוּתֶּרֶת", "לִינָּשֵׂא."] ∧
     (words.drop 11).take 8 = ["אֲסוּרָה", "לִינָּשֵׂא.", "אֲנִי", "אוֹמֵר.", "נַעֲשׂוּ", "לוֹ", "נִיסִּים", "וְחָיָה."]) ∧
    (mayMarry true s ≠ mayMarry false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 2).take 2 = ["מוּתֶּרֶת", "לִינָּשֶׂא."] ∧
     (words.drop 13).take 6 = ["אֲנִי", "אוֹמֵר.", "נַעֲשׂוּ", "לוֹ", "נִיסִּים", "וְחָיָה."]) ∧
    (mayMarry r s = false ↔ r = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.HaggaiAndThePossibilityOfSurvival
