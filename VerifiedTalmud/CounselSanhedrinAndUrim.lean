import VerifiedTalmud.Catalog
/-! 3b:30–32. The three flags mark taking counsel with Aḥitophel, consulting the Sanhedrin (Benaiah son of Jehoiada) and asking the Urim and Tummim (Abiathar). Rav Yosef derives the order from the verse that ends with Joab, the commander. With the counsel given, readiness depends only on the Sanhedrin and the Urim and Tummim. -/
namespace Talmud.CounselSanhedrinAndUrim
open Catalog

def paragraph30 : List String := ["מיד", "יועצים", "באחיתופל", "ונמלכין", "בסנהדרין", "ושואלין", "באורים", "ותומים"]
def paragraph31 : List String := ["אמר", "רב", "יוסף", "מאי", "קרא", "(דכתיב)", "(דברי", "הימים", "א", "כז)ואחרי", "אחיתופל", "בניהו", "בן", "יהוידע", "ואביתר", "ושר", "צבא", "למלך", "יואב"]
def paragraph32 : List String := ["אחיתופל", "זה", "יועץ", "וכן", "הוא", "אומר", "(שמואל", "ב", "טז)", "ועצת", "אחיתופל", "אשר", "יעץ", "בימים", "ההם", "כאשר", "ישאל", "(איש)", "בדבר", "האלהים"]

def words : List String := paragraph30 ++ paragraph31 ++ paragraph32
abbrev readyForWar (counsel sanhedrin urim : Bool) := counsel && sanhedrin && urim

def inPassage (p : Person) : Bool :=
  if p = «achitofel» then decide ((words.drop 1).take 2 = ["יועצים", "באחיתופל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «beniyahu» then decide ((words.drop 19).take 3 = ["בניהו", "בן", "יהוידע"]) else
  if p = «abiathar» then decide ((words.drop 22).take 1 = ["ואביתר"]) else
  if p = «yoav» then decide ((words.drop 25).take 2 = ["למלך", "יואב"]) else
  false

theorem textualCase (a s u : Bool) :
    (inPassage «achitofel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «beniyahu» = true ∧
     inPassage «abiathar» = true ∧
     inPassage «yoav» = true ∧
     (words.drop 1).take 7 = ["יועצים", "באחיתופל", "ונמלכין", "בסנהדרין", "ושואלין", "באורים", "ותומים"]) ∧
    (readyForWar a s u = true ↔ (a = true ∧ s = true ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> cases u <;> decide

theorem consequence (s u : Bool) :
    (inPassage «achitofel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «beniyahu» = true ∧
     inPassage «abiathar» = true ∧
     inPassage «yoav» = true ∧
     (words.drop 27).take 3 = ["אחיתופל", "זה", "יועץ"]) ∧
    (readyForWar true s u = (s && u)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases u <;> decide

end Talmud.CounselSanhedrinAndUrim
