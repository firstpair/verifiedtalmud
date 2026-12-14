import VerifiedTalmud.Catalog
/-! 16b:27–28. The verse promises that one will chase a thousand; he felled eight hundred at one time. The passage speaks of David, who is not named in these paragraphs. The heavenly voice cites the verse that excepts the matter of Uriah the Hittite. -/
namespace Talmud.SighOverTwoHundred
open Catalog

def paragraph27 : List String := ["על", "שמונה", "מאות", "חלל", "בפעם", "אחת", "שהיה", "זורק", "חץ", "ומפיל", "שמונה", "מאות", "חלל", "בפעם", "אחת", "והיה", "מתאנח", "על", "מאתים", "דכתיב", "(דברים", "לב,", "ל)", "איכה", "ירדף", "אחד", "אלף"]
def paragraph28 : List String := ["יצתה", "בת", "קול", "ואמרה", "(מלכים", "א", "טו,", "ה)", "רק", "בדבר", "אוריה", "החתי"]

def words : List String := paragraph27 ++ paragraph28
abbrev shortfall (promised slain : Nat) : Nat := promised - slain
abbrev promiseKept (rightInAll uriahMatter : Bool) := rightInAll && !uriahMatter

def inPassage (p : Person) : Bool :=
  if p = «uriah-the-hittite» then decide ((words.drop 37).take 2 = ["אוריה", "החתי"]) else
  false

theorem textualCase  :
    (inPassage «uriah-the-hittite» = true ∧
     (words.drop 15).take 4 = ["והיה", "מתאנח", "על", "מאתים"]) ∧
    (shortfall 1000 800 = 200) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «uriah-the-hittite» = true ∧
     (words.drop 35).take 4 = ["רק", "בדבר", "אוריה", "החתי"]) ∧
    (promiseKept true u = false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SighOverTwoHundred
