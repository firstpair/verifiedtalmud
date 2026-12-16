import VerifiedTalmud.Catalog
/-! 36b:13. Given the experience of insult and the two positive qualities, the teaching describes both refraining from insult and withholding a retort. The baraita also speaks of acting from love and rejoicing amid suffering. Model the conjunction of its descriptions. -/
namespace Talmud.TheUnansweredInsultAndTheSun
open Catalog

def words : List String := ["תנו", "רבנן", "הנעלבין", "ואינן", "עולבים", "שומעין", "חרפתן", "ואין", "משיבין", "עושין", "מאהבה", "ושמחין", "ביסורין", "עליהן", "הכתוב", "אומר", "(שופטים", "ה,", "לא)", "ואוהביו", "כצאת", "השמש", "בגבורתו"]

abbrev praised609 (insults replies love joy : Bool) := !insults && !replies && love && joy

theorem textualCase (i r : Bool) :
    ((words.drop 2).take 7 = ["הנעלבין", "ואינן", "עולבים", "שומעין", "חרפתן", "ואין", "משיבין"]) ∧
    (praised609 i r true true = true ↔ i = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

theorem consequence (l j : Bool) :
    ((words.drop 9).take 4 = ["עושין", "מאהבה", "ושמחין", "ביסורין"] ∧
     (words.drop 19).take 4 = ["ואוהביו", "כצאת", "השמש", "בגבורתו"]) ∧
    (praised609 false false l j = true ↔ l = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases j <;> decide

end Talmud.TheUnansweredInsultAndTheSun
