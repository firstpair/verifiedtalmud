import VerifiedTalmud.Catalog
/-! 38b:8. The first flag says the words “in the name of the Lord” are said; the second that the speaker pauses before them. Rava rules that the pause spoils the recitation whatever else is said. Rava requires the whole phrase to be said together, so with the words said the recitation is proper exactly when there is no pause. -/
namespace Talmud.BlessedIsHeWhoComesWithoutPause
open Catalog

def words : List String := ["אמר", "רבא", "לא", "לימא", "איניש", "ברוך", "הבא", "והדר", "בשם", "ה'", "אלא", "ברוך", "הבא", "בשם", "ה'", "בהדדי", "א\"ל", "רב", "ספרא"]

abbrev properBlessing (saysInTheName pausesBefore : Bool) : Bool := saysInTheName && !pausesBefore

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "לא"]) else
  if p = «rav-safra» then decide ((words.drop 17).take 2 = ["רב", "ספרא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 2).take 8 = ["לא", "לימא", "איניש", "ברוך", "הבא", "והדר", "בשם", "ה'"]) ∧
    (properBlessing s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 10).take 6 = ["אלא", "ברוך", "הבא", "בשם", "ה'", "בהדדי"]) ∧
    (properBlessing true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BlessedIsHeWhoComesWithoutPause
