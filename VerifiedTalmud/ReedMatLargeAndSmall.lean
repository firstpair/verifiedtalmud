import VerifiedTalmud.Catalog
/-! 16a:5. The flags mark that the mat is large and that it serves for sleeping. A large mat, made for roofing, may be used; a small one, a vessel for lying on, may not. The flags mark that the mat is large and that it receives impurity. Rabbi Eliezer holds that even the large mat receives impurity, so it too may not be used; roofing would need a mat that is large and not susceptible. -/
namespace Talmud.ReedMatLargeAndSmall
open Catalog

def words : List String := ["מחצלת", "הקנים", "גדולה", "מסככין", "בה", "קטנה", "אין", "מסככין", "בה", "ר'", "אליעזר", "אומר", "אף", "היא", "מקבלת", "טומאה", "ואין", "מסככין", "בה:"]

abbrev mayRoofWithMat (large forSleeping : Bool) : Bool := large && !forSleeping
abbrev roofByEliezer (large receivesImpurity : Bool) : Bool := large && !receivesImpurity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 1 = ["אליעזר"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 7 = ["גדולה", "מסככין", "בה", "קטנה", "אין", "מסככין", "בה"]) ∧
    (mayRoofWithMat l s = true ↔ l = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (l i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 6 = ["אף", "היא", "מקבלת", "טומאה", "ואין", "מסככין"]) ∧
    (roofByEliezer l i = true ↔ l = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

end Talmud.ReedMatLargeAndSmall
