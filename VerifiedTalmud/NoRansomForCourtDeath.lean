import VerifiedTalmud.Catalog
/-! 6b:12–13. The first flag marks a death at the hand of Heaven, for which the ransom of the goring ox shows payment atones; the second a death imposed by a court, for which the verse “anything dedicated of men shall not be redeemed” bars payment. The first flag marks the word “anything” (כל) in the verse, the second that the death penalty is a severe one; the severe ones are barred in any case, and “anything” extends the bar to the lesser ones. -/
namespace Talmud.NoRansomForCourtDeath
open Catalog

def paragraph12 : List String := ["לכדתניא", "רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "לפי", "שמצינו", "למומתים", "בידי", "שמים", "שנותנין", "ממון", "ומתכפר", "להם", "שנאמר", "(שמות", "כא,", "ל)", "אם", "כופר", "יושת", "עליו", "יכול", "אף", "בידי", "אדם", "כן", "תלמוד", "לומר", "כל", "חרם", "לא", "יפדה"]
def paragraph13 : List String := ["אין", "לי", "אלא", "מיתות", "חמורות", "שלא", "ניתנה", "שגגתן", "לכפרה", "מיתות", "קלות", "שניתנה", "שגגתן", "לכפרה", "מנין", "תלמוד", "לומר", "כל", "חרם:"]

def words : List String := paragraph12 ++ paragraph13
abbrev ransomAvailable (byHeaven byCourt : Bool) := byHeaven && !byCourt
abbrev ransomBarred (verseKolCherem severeDeath : Bool) := severeDeath || verseKolCherem

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 1).take 8 = ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 27).take 5 = ["יכול", "אף", "בידי", "אדם", "כן"]) ∧
    (ransomAvailable h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 47).take 6 = ["מיתות", "קלות", "שניתנה", "שגגתן", "לכפרה", "מנין"]) ∧
    (ransomBarred true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NoRansomForCourtDeath
