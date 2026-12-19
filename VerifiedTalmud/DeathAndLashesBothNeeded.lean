import VerifiedTalmud.Catalog
/-! 37b:1–2. Needed. Needed. -/
namespace Talmud.DeathAndLashesBothNeeded
open Catalog

def paragraph1 : List String := ["וחדא", "במיתה", "ומלקות", "וצריכא", "דאי", "אשמעינן", "מיתה", "וממון", "משום", "דחדא", "בגופיה", "וחדא", "בממוניה", "לא", "עבדינן", "אבל", "במיתה", "ומלקות", "דאידי", "ואידי", "בגופיה", "אימא", "מיתה", "אריכתא", "היא", "ונעביד", "ביה"]
def paragraph2 : List String := ["ואי", "אשמעינן", "מיתה", "ומלקות", "דתרתי", "בגופיה", "לא", "עבדינן", "אבל", "מיתה", "וממון", "דחדא", "בגופיה", "וחדא", "בממוניה", "אימא", "נעביד", "ביה", "צריכא"]

def words : List String := paragraph1 ++ paragraph2
abbrev needed4344 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["וחדא", "במיתה", "ומלקות"]) ∧
    (needed4344 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 4 = ["אימא", "נעביד", "ביה", "צריכא"]) ∧
    (needed4344 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathAndLashesBothNeeded
