import VerifiedTalmud.Catalog
/-! 86a:5. Model the baraita’s two classes by repentance. A constant answer treats both alike. Only the two classes in Rabbi Elazar’s interpretation are considered. -/
namespace Talmud.TwoClausesOfAbsolution
open Catalog

def words : List String := ["אמר", "מר", "לפי", "שנאמר", "בחורב", "ונקה", "מנא", "לן", "דתניא", "ר'", "אלעזר", "אומר", "אי", "אפשר", "לומר", "נקה", "שכבר", "נאמר", "לא", "ינקה", "ואי", "אפשר", "לומר", "לא", "ינקה", "שכבר", "נאמר", "נקה", "הא", "כיצד", "מנקה", "הוא", "לשבין", "ואינו", "מנקה", "לשאינן", "שבין"]

abbrev absolves (repents : Bool) := repents
abbrev fits (rule : Bool → Bool) := rule true = true ∧ rule false = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 9).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 12).take 4 = ["אי", "אפשר", "לומר", "נקה"] ∧
     (words.drop 20).take 5 = ["ואי", "אפשר", "לומר", "לא", "ינקה"]) ∧
    (¬ fits (fun _ => c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool → Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 30).take 7 = ["מנקה", "הוא", "לשבין", "ואינו", "מנקה", "לשאינן", "שבין"]) ∧
    (fits f ↔ f = absolves) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨t,u⟩; funext b; cases b; exact u; exact t
  · intro h; rw [h]; decide

end Talmud.TwoClausesOfAbsolution
