import VerifiedTalmud.Catalog
/-! 17b:1. Compare the two pairs of declarations proposed in the question to Rav Huna. Tomorrow adds a day beyond the first term. Repeating today’s starting point does not. Count commitments, leaving the schedule of performance open. Compare Rav Huna and Shmuel on the two offsets under discussion. The textual difficulty for Rav Huna does not amount here to a rejection of his ruling. -/
namespace Talmud.AContrastWithinNaziriteVows
open Catalog

def words : List String := ["אין", "נדר", "בתוך", "נדר", "קשיא"]
def context17ap5 : List String := ["ולרב", "הונא", "אדתנא", "אין", "שבועה", "בתוך", "שבועה", "ליתני", "יש", "נדר", "בתוך", "נדר", "ואין", "נדר", "בתוך", "נדר", "הריני", "נזיר", "היום", "הריני", "נזיר", "למחר", "יש", "נדר", "בתוך", "נדר", "הריני", "נזיר", "היום", "הריני", "נזיר", "היום"]
def context17ap4 : List String := ["גמ׳", "אמר", "רב", "הונא", "לא", "שנו", "אלא", "דאמר", "הריני", "נזיר", "היום", "הריני", "נזיר", "למחר", "דמיגו", "דקא", "מיתוסף", "יומא", "יתירא", "חיילא", "נזירות", "על", "נזירות", "אבל", "אמר", "הריני", "נזיר", "היום", "הריני", "נזיר", "היום", "אין", "חלה", "נזירות", "על", "נזירות", "ושמואל", "אמר", "אפילו", "אמר", "הריני", "נזיר", "היום", "הריני", "נזיר", "היום", "חלה", "נזירות", "עליה"]


def commitments (alwaysCount : Bool) (offset : Nat) := if alwaysCount || decide (0 < offset) then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context17ap5.drop 0).take 2 = ["ולרב", "הונא"]) else
  if p = «shmuel-(amora)» then decide ((context17ap4.drop 36).take 2 = ["ושמואל", "אמר"]) else
  false

theorem omitted :
    (inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context17ap5.drop 16).take 10 = ["הריני", "נזיר", "היום", "הריני", "נזיר", "למחר", "יש", "נדר", "בתוך", "נדר"] ∧
     (context17ap4.drop 14).take 5 = ["דמיגו", "דקא", "מיתוסף", "יומא", "יתירא"] ∧
     (words.drop 0).take 4 = ["אין", "נדר", "בתוך", "נדר"]) ∧
    (commitments false 0 < commitments false 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem difficulty (n : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context17ap4.drop 14).take 5 = ["דמיגו", "דקא", "מיתוסף", "יומא", "יתירא"] ∧
     (words.drop 4).take 1 = ["קשיא"]) ∧
    (n ≤ 1 → (commitments false n ≠ commitments true n ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> decide

end Talmud.AContrastWithinNaziriteVows
