import VerifiedTalmud.Catalog
/-! 50a:17. For a single attribution to Rabbi Yishmael, acceptance of the opening clause leaves the entire test dependent on the closing clause. This is the point at which the objection separates Rabbah and Rav Yosef. Under the objection to Rav Yosef, neither proposed authority fits the conclusion. No assignment of the opening clause to either candidate repairs that defect. -/
namespace Talmud.PitClausesAndTheirAttributions
open Catalog

def words : List String := ["מיתיבי", "החופר", "בור", "ברשות", "היחיד", "ופתחו", "לרה\"ר", "חייב", "ברה\"י", "הסמוכה", "לרה\"ר", "פטור", "בשלמא", "לרבה", "כולה", "ר'", "ישמעאל", "היא", "אלא", "לרב", "יוסף", "בשלמא", "רישא", "רבי", "ישמעאל", "אלא", "סיפא", "מני", "לא", "ר'", "ישמעאל", "ולא", "ר\"ע"]

def oneAuthor (first last : Bool) := first && last

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 13).take 1 = ["לרבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 19).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 16).take 1 = ["ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 32).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 6 = ["בשלמא", "לרבה", "כולה", "ר'", "ישמעאל", "היא"] ∧
     (words.drop 18).take 7 = ["אלא", "לרב", "יוסף", "בשלמא", "רישא", "רבי", "ישמעאל"]) ∧
    (oneAuthor true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 8 = ["אלא", "סיפא", "מני", "לא", "ר'", "ישמעאל", "ולא", "ר\"ע"]) ∧
    ((oneAuthor a false || oneAuthor b false) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PitClausesAndTheirAttributions
