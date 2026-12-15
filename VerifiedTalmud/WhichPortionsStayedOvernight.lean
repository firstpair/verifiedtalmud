import VerifiedTalmud.Catalog
/-! 104b:9–10. Compare an inclusive reading of the overnight clause with one limited to portions offered on the altar. The predicate records support from this citation only. The underlying question about flesh remains open here. -/
namespace Talmud.WhichPortionsStayedOvernight
open Catalog

def paragraph9 : List String := ["תא", "שמע", "פרים", "הנשרפים", "ושעירים", "הנשרפין", "מועלין", "בהן", "משהוקדשו", "נשחטו", "הוכשרו", "ליפסל", "בטבול", "יום", "ובמחוסר", "כיפורים", "ובלינה", "מאי", "לאו", "לינת", "בשר"]
def paragraph10 : List String := ["לא", "לינת", "אימורין"]

def words : List String := paragraph9 ++ paragraph10
inductive Portion where | flesh | altar deriving DecidableEq
abbrev cited (broad : Bool) (p : Portion) := p = .altar ∨ broad = true

theorem textualCase (b : Bool) :
    ((words.drop 16).take 5 = ["ובלינה", "מאי", "לאו", "לינת", "בשר"]) ∧
    (cited b .flesh ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Portion) :
    ((words.drop 21).take 3 = ["לא", "לינת", "אימורין"]) ∧
    ((cited true p ∧ ¬ cited false p) ↔ p = .flesh) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhichPortionsStayedOvernight
