import VerifiedTalmud.Catalog
/-! 40a:7. The first flag marks the declaration “let them not enslave her”, the second that it was said at the time of death. The heirs are compelled to write her a bill of manumission. Do you not agree that her children remain slaves? The first flag of childFree marks the mother’s release, the second birth after it. Rabbi Asi is the Amora of the Land of Israel, colleague of Rabbi Ammi. -/
namespace Talmud.DeathbedManumission
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "מי", "שאמר", "בשעת", "מיתתו", "פלונית", "שפחתי", "אל", "ישתעבדו", "בה", "לאחר", "מותי", "כופין", "את", "היורשים", "וכותבין", "לה", "גט", "שחרור", "אמרו", "לפניו", "רבי", "אמי", "ורבי", "אסי", "רבי", "אי", "אתה", "מודה", "שבניה", "עבדים"]

abbrev compelled (declared dying : Bool) := declared && dying
abbrev childFree (motherFreed bornAfter : Bool) := motherFreed && bornAfter

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 0).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["יוחנן", "מי", "שאמר"]) else
  if p = «rabbi-ammi» then decide ((words.drop 26).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 28).take 2 = ["ורבי", "אסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 17).take 7 = ["כופין", "את", "היורשים", "וכותבין", "לה", "גט", "שחרור"]) ∧
    (compelled true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 30).take 6 = ["רבי", "אי", "אתה", "מודה", "שבניה", "עבדים"]) ∧
    (childFree true false = false ∧ childFree true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DeathbedManumission
