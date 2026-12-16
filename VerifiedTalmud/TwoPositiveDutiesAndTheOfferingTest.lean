import VerifiedTalmud.Catalog
/-! 3a:19–21. The Paschal offering and circumcision are positive duties. Even an inadvertent omission fails the prohibition requirement developed here. Within the stated comparison, a qualifying inadvertent violation must concern a command to refrain. Other requirements are held fixed. -/
namespace Talmud.TwoPositiveDutiesAndTheOfferingTest
open Catalog

def paragraph19 : List String := ["דקתני", "סיפא", "פסח", "ומילה", "במצות", "עשה", "פסח", "ומילה", "אמאי", "קתני", "להו"]
def paragraph20 : List String := ["ואיתימא", "לאיתויי", "קרבן", "עליהון", "מי", "מייתי", "והתני'", "הוקשה", "כל", "התורה", "כולה", "לעבודת", "כוכבים", "דכתיב", "(במדבר", "טו,", "כט)", "תורה", "אחת", "יהיה", "לכם", "לעושה", "בשגגה", "והנפש", "אשר", "תעשה", "ביד", "רמה"]
def paragraph21 : List String := ["מה", "עבודת", "כוכבים", "שב", "ואל", "תעשה", "אף", "כל", "שב", "ואל", "תעשה"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev passes119 (prohibition inadvertent : Bool) := prohibition && inadvertent

theorem textualCase  :
    ((words.drop 2).take 4 = ["פסח", "ומילה", "במצות", "עשה"] ∧
     (words.drop 11).take 6 = ["ואיתימא", "לאיתויי", "קרבן", "עליהון", "מי", "מייתי"]) ∧
    ([false,false].map (fun p => passes119 p true) = [false,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p i : Bool) :
    ((words.drop 39).take 11 = ["מה", "עבודת", "כוכבים", "שב", "ואל", "תעשה", "אף", "כל", "שב", "ואל", "תעשה"]) ∧
    (passes119 p i = true → p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.TwoPositiveDutiesAndTheOfferingTest
