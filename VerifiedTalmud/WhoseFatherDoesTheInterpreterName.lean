import VerifiedTalmud.Catalog
/-! 31b:12. Assume a speaker must avoid naming his own father. Exempted means not having to change the name. Test the objection to this identification without inferring the answer from later paragraphs. -/
namespace Talmud.WhoseFatherDoesTheInterpreterName
open Catalog

def words : List String := ["תנו", "רבנן", "חכם", "משנה", "שם", "אביו", "ושם", "רבו", "תורגמן", "אינו", "משנה", "לא", "שם", "אביו", "ולא", "שם", "רבו", "אבוה", "דמאן", "אילימא", "אבוה", "דמתורגמן", "אטו", "תורגמן", "לאו", "בר", "חיובא", "הוא"]

abbrev consistent (own exempted : Bool) := ¬ (own = true ∧ exempted = true)

theorem textualCase (own : Bool) :
    ((words.drop 2).take 6 = ["חכם", "משנה", "שם", "אביו", "ושם", "רבו"] ∧
     (words.drop 8).take 3 = ["תורגמן", "אינו", "משנה"]) ∧
    (consistent own true ↔ own = false) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

theorem consequence (e : Bool) :
    ((words.drop 19).take 9 = ["אילימא", "אבוה", "דמתורגמן", "אטו", "תורגמן", "לאו", "בר", "חיובא", "הוא"]) ∧
    (consistent true e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WhoseFatherDoesTheInterpreterName
