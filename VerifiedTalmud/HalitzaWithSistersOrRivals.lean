import VerifiedTalmud.Catalog
/-! 27a:10–12. The first flag records that the ḥalitza was performed with a rival wife rather than with a sister; the second that the levirate bond is strong enough to make the rival like a forbidden relative. Rav Ashi denies the second. Ḥalitza with the sisters leaves the rival wives bound; ḥalitza with the rival wives frees the sisters, since the bond does not make the rival a forbidden relative. -/
namespace Talmud.HalitzaWithSistersOrRivals
open Catalog

def paragraph10 : List String := ["שמואל", "נמי", "התחיל", "ולא", "התחיל", "קאמר", "התחיל", "באחיות", "לא", "יגמור", "בצרות", "דתנן", "אסור", "אדם", "בצרת", "קרובת", "חלוצתו", "התחיל", "בצרות", "יגמור", "אף", "באחיות", "דתנן", "מותר", "אדם", "בקרובת", "צרת", "חלוצתו"]
def paragraph11 : List String := ["רב", "אשי", "אמר", "לעולם", "כדקאמרת", "ומשום", "דלא", "אלימא", "זיקה", "לשויי", "לצרה", "כערוה"]
def paragraph12 : List String := ["תניא", "כוותיה", "דרב", "אשי", "חלץ", "לאחיות", "לא", "נפטרו", "צרות", "הא", "לצרות", "נפטרו", "אחיות", "מאי", "טעמא", "לאו", "משום", "דקסבר", "יש", "זיקה", "ולא", "אלימא", "זיקה", "לשוייה", "לצרה", "כערוה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev exemptsOtherGroup (performedOnRival bondMakesRivalForbidden : Bool) := performedOnRival || bondMakesRivalForbidden

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["שמואל", "נמי", "התחיל"]) else
  if p = «rav-ashi» then decide ((words.drop 28).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 7 = ["ומשום", "דלא", "אלימא", "זיקה", "לשויי", "לצרה", "כערוה"]) ∧
    (exemptsOtherGroup r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 44).take 9 = ["חלץ", "לאחיות", "לא", "נפטרו", "צרות", "הא", "לצרות", "נפטרו", "אחיות"]) ∧
    (exemptsOtherGroup false false = false ∧ exemptsOtherGroup true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalitzaWithSistersOrRivals
