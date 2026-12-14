import VerifiedTalmud.Catalog
/-! 30a:17. Rav Pappa: the baraita means the householder may not retract from his deal with the priest. Flags: the one retracting is the owner; the produce has been pulled. The priest may retract, like a buyer who paid but did not yet pull the goods. -/
namespace Talmud.PriestMayRetractButNotTheOwner
open Catalog

def words : List String := ["ואם", "בא", "לחזור", "אינו", "חוזר", "אמר", "רב", "פפא", "לא", "שנו", "אלא", "בעל", "הבית", "בכהן", "אבל", "כהן", "בבעל", "הבית", "אם", "בא", "לחזור", "חוזר", "דתנן", "נתן", "לו", "מעות", "ולא", "משך", "הימנו", "פירות", "יכול", "לחזור", "בו:"]

abbrev mayRetract (isOwner pulled : Bool) := !isOwner && !pulled

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 5).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 14 = ["ואם", "בא", "לחזור", "אינו", "חוזר", "אמר", "רב", "פפא", "לא", "שנו", "אלא", "בעל", "הבית", "בכהן"]) ∧
    (mayRetract true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 8 = ["אבל", "כהן", "בבעל", "הבית", "אם", "בא", "לחזור", "חוזר"]) ∧
    (mayRetract false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PriestMayRetractButNotTheOwner
