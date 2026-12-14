import VerifiedTalmud.Catalog
/-! 35b:14–15. The flags record whether the animal was killed and whether it was killed by ritual slaughter. On this reading of Rabbi Shimon, blood of the slain counts as a drink and enables, while blood of slaughter does not. The flags record whether the verse is read as permitting benefit and whether it is read as a rule of susceptibility. The Gemara reads it as permitting benefit from the blood of disqualified consecrated animals, so it teaches nothing about susceptibility. -/
namespace Talmud.BloodOfTheSlain
open Catalog

def paragraph14 : List String := ["ומאי", "שנא", "דם", "חללים", "דמכשיר", "דכתיב", "(במדבר", "כג,", "כד)", "ודם", "חללים", "ישתה"]
def paragraph15 : List String := ["דם", "שחיטה", "נמי", "כתיב", "(דברים", "יב,", "טז)", "על", "הארץ", "תשפכנו", "כמים", "ההוא", "למישרי", "דמן", "דפסולי", "המוקדשין", "בהנאה", "הוא", "דאתא"]

def words : List String := paragraph14 ++ paragraph15
abbrev rendersSusceptible (killed bySlaughter : Bool) := killed && !bySlaughter
abbrev verseTeaches (aboutBenefit aboutSusceptibility : Bool) := aboutBenefit && !aboutSusceptibility

theorem textualCase (k s : Bool) :
    ((words.drop 9).take 3 = ["ודם", "חללים", "ישתה"]) ∧
    (rendersSusceptible k s = true ↔ k = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence (b s : Bool) :
    ((words.drop 23).take 8 = ["ההוא", "למישרי", "דמן", "דפסולי", "המוקדשין", "בהנאה", "הוא", "דאתא"]) ∧
    (verseTeaches b s = true ↔ b = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.BloodOfTheSlain
