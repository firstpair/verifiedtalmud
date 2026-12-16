import VerifiedTalmud.Catalog
/-! 91a:7. Use false for a claim of the earlier group, illustrated by Yosei’s marriage contract ruling. Huna reads the later group as retaining all earlier claims. The additional ruling distinguishes the groups. Its acceptance by the later group does not imply assent by the earlier one. -/
namespace Talmud.TheDirectionOfConcessionInRavHunasReading
open Catalog

def words : List String := ["ר'", "יוסי", "אומר", "כתובתה", "על", "נכסי", "בעלה", "וכו':", "אמר", "רב", "הונא", "בתראי", "מודו", "לקמאי", "קמאי", "לא", "מודו", "לבתראי"]

abbrev accepts120 (later extensionClaim : Bool) := later || !extensionClaim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ר'", "יוסי"]) else
  if p = «rav-huna» then decide ((words.drop 9).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 7 = ["ר'", "יוסי", "אומר", "כתובתה", "על", "נכסי", "בעלה"] ∧
     (words.drop 8).take 6 = ["אמר", "רב", "הונא", "בתראי", "מודו", "לקמאי"]) ∧
    (accepts120 false c = true → accepts120 true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 14).take 4 = ["קמאי", "לא", "מודו", "לבתראי"]) ∧
    ((accepts120 true c = true ∧ accepts120 false c = false) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheDirectionOfConcessionInRavHunasReading
