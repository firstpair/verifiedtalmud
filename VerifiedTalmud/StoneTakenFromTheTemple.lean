import VerifiedTalmud.Catalog
/-! 99b:6. The first flag marks giving the stone away, the second dwelling beneath it after building it in. By giving it to his friend he misuses it. Building it in is not yet misuse; only dwelling beneath it to the value of a peruta is. The Gemara cites this against what it infers Shmuel holds about compensation to a common person. -/
namespace Talmud.StoneTakenFromTheTemple
open Catalog

def words : List String := ["למימרא", "דסבר", "שמואל", "דין", "הדיוט", "לאו", "כדין", "גבוה", "דמי", "והתנן", "נטל", "אבן", "או", "קורה", "מהקדש", "לא", "מעל", "נתנה", "לחבירו", "הוא", "מעל", "וחבירו", "לא", "מעל", "בנאה", "בתוך", "ביתו", "לא", "מעל", "עד", "שידור", "תחתיה", "בשוה", "פרוטה"]

abbrev misused (gaveAway dweltBeneath : Bool) : Bool := gaveAway || dweltBeneath

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["דסבר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 7 = ["נתנה", "לחבירו", "הוא", "מעל", "וחבירו", "לא", "מעל"]) ∧
    (misused true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 10 = ["בנאה", "בתוך", "ביתו", "לא", "מעל", "עד", "שידור", "תחתיה", "בשוה", "פרוטה"]) ∧
    (misused false false = false ∧ misused false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoneTakenFromTheTemple
