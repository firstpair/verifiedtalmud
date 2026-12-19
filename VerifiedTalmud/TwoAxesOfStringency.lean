import VerifiedTalmud.Catalog
/-! 18a:6. Restrict the model to the two contrasting cases. An oath reaches the intangible example. A vow can restrict an object of a commanded act. Neither example supplies a ranking for all purposes. The answer turns to the specific warning about an oath. It is a textual criterion independent of differences in subject matter. -/
namespace Talmud.TwoAxesOfStringency
open Catalog

def words : List String := ["ומאי", "חומרא", "דשבועה", "מנדר", "אילימא", "משום", "דחיילא", "אפילו", "על", "דבר", "שאין", "בו", "ממש", "נדר", "נמי", "חמור", "שכן", "חל", "על", "המצווה", "כרשות", "אלא", "משום", "דכתיב", "בה", "בשבועה", "לא", "ינקה"]

def applies (oath noObject commanded : Bool) :=
  if oath then !commanded else !noObject
def specialWarning (oath : Bool) := oath

theorem textualCase  :
    ((words.drop 6).take 7 = ["דחיילא", "אפילו", "על", "דבר", "שאין", "בו", "ממש"] ∧
     (words.drop 16).take 5 = ["שכן", "חל", "על", "המצווה", "כרשות"]) ∧
    (applies true true false = true ∧ applies false true false = false ∧ applies true false true = false ∧ applies false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["אלא", "משום", "דכתיב", "בה", "בשבועה", "לא", "ינקה"]) ∧
    (specialWarning true = true ∧ specialWarning false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAxesOfStringency
