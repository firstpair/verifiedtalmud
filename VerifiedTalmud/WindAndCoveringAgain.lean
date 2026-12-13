import VerifiedTalmud.Catalog
/-! 33a:6. Under Rabbi Yoḥanan’s qualification transmitted by Rabba bar bar Ḥana, the distinction between a person’s covering and wind cover affects the renewed duty only after exposure. When the covering remains in place either origin gives the same exemption. For a new exposure, exemption identifies human covering within the two possibilities. -/
namespace Talmud.WindAndCoveringAgain
open Catalog

def words : List String := ["ותפשוט", "ליה", "מהא", "דתנן", "כסהו", "ונתגלה", "פטור", "מלכסות", "כסהו", "הרוח", "חייב", "לכסות", "ואמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "לא", "שנו", "אלא", "שחזר", "ונתגלה", "אבל", "לא", "חזר", "ונתגלה", "פטור", "מלכסות"]

def renew (wind exposed : Bool) := wind && exposed

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 13).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 3 = ["יוחנן", "לא", "שנו"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["כסהו", "ונתגלה", "פטור", "מלכסות"] ∧
     (words.drop 8).take 4 = ["כסהו", "הרוח", "חייב", "לכסות"] ∧
     (words.drop 19).take 5 = ["לא", "שנו", "אלא", "שחזר", "ונתגלה"]) ∧
    (renew true e ≠ renew false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w e : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 6 = ["אבל", "לא", "חזר", "ונתגלה", "פטור", "מלכסות"]) ∧
    (renew w e = false ↔ w = false ∨ e = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

end Talmud.WindAndCoveringAgain
