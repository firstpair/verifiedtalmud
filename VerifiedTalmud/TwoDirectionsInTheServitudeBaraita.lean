import VerifiedTalmud.Catalog
/-! 18a:5. Read the listed grounds in the case stipulated by the baraita. Rav Sheshet distinguishes designation for marriage, which removes the maidservant from these forms of release. Assume no additional ground. The clarification in 18a:7 gives this extra route to the undesignated maidservant. Isolate when it adds a release beyond the common grounds. -/
namespace Talmud.TwoDirectionsInTheServitudeBaraita
open Catalog

def words : List String := ["תנו", "רבנן", "יש", "בעברי", "שאין", "בעבריה", "ויש", "בעבריה", "שאין", "בעברי", "יש", "בעברי", "שהוא", "יוצא", "בשנים", "וביובל", "ובמיתת", "האדון", "מה", "שאין", "כן", "בעבריה", "ויש", "בעבריה", "שהרי", "עבריה", "יוצאה", "בסימנין", "ואינה", "נמכרת", "ונשנית", "ומפדין", "אותה", "בעל", "כורחו", "מה", "שאין", "כן", "בעברי:"]

def context18ap6 : List String := ["אמר", "מר", "יש", "בעברי", "שאין", "בעבריה", "ורמינהי", "יתירה", "עליו", "אמה", "העבריה", "שקונה", "עצמה", "בסימנין", "אמר", "רב", "ששת", "כגון", "שיעדה"]
def context18ap7 : List String := ["יעדה", "פשיטא", "גיטא", "בעיא", "מהו", "דתימא", "לא", "ליבטלה", "הילכתא", "מינה", "קמ\"ל", "אי", "הכי", "אמאי", "יוצאה", "בסימנין", "ה\"ק", "אם", "לא", "יעדה", "יוצאה", "אף", "בסימנין:"]
def ordinary (term jubilee death : Bool) := term || jubilee || death
def leaves (designated ordinaryGround signs : Bool) := !designated && (ordinaryGround || signs)
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context18ap6.drop 14).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase (t j d designated : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 10).take 12 = ["יש", "בעברי", "שהוא", "יוצא", "בשנים", "וביובל", "ובמיתת", "האדון", "מה", "שאין", "כן", "בעבריה"]) ∧
    (((context18ap6.drop 17).take 2 = ["כגון", "שיעדה"]) ∧ (ordinary t j d ≠ leaves designated (ordinary t j d) false ↔ designated = true ∧ (t = true ∨ j = true ∨ d = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases j <;> cases d <;> cases designated <;> decide

theorem consequence (assigned common : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 22).take 6 = ["ויש", "בעבריה", "שהרי", "עבריה", "יוצאה", "בסימנין"]) ∧
    (((context18ap7.drop 17).take 6 = ["אם", "לא", "יעדה", "יוצאה", "אף", "בסימנין:"]) ∧ (leaves assigned common true ≠ leaves assigned common false ↔ assigned = false ∧ common = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases assigned <;> cases common <;> decide

end Talmud.TwoDirectionsInTheServitudeBaraita
