import VerifiedTalmud.Catalog
/-! 4b:9–10. “And he shall atone” is written three times: atonement even with three, two or one placements; with none there is no atonement. The flag marks Rabbi Shimon’s view (ר"ש in a baraita, taken as Rabbi Shimon bar Yoḥai). He holds the roofing needs no verse; the Rabbis hold it does. -/
namespace Talmud.AtonementByThreeTwoOrOne
open Catalog

def paragraph9 : List String := ["תלמוד", "לומר", "וכפר", "וכפר", "וכפר", "מפני", "הדין", "כיפר", "אע\"פ", "שלא", "נתן", "אלא", "שלשה", "כיפר", "אף", "על", "פי", "שלא", "נתן", "אלא", "שתים", "כיפר", "אע\"פ", "שלא", "נתן", "אלא", "אחת"]
def paragraph10 : List String := ["ור\"ש", "ורבנן", "בהא", "פליגי", "ר\"ש", "סבר", "סככא", "לא", "בעי", "קרא", "ורבנן", "סברי", "סככא", "בעי", "קרא"]

def words : List String := paragraph9 ++ paragraph10
abbrev atoned (placements : Nat) : Bool := decide (1 ≤ placements)
abbrev roofingNeedsVerse (shimon : Bool) : Bool := !shimon

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 31).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["תלמוד", "לומר", "וכפר", "וכפר", "וכפר"]) ∧
    (atoned 3 = true ∧ atoned 1 = true ∧ atoned 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 9 = ["סככא", "לא", "בעי", "קרא", "ורבנן", "סברי", "סככא", "בעי", "קרא"]) ∧
    (roofingNeedsVerse s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AtonementByThreeTwoOrOne
