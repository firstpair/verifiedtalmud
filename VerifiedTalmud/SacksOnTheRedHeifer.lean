import VerifiedTalmud.Catalog
/-! 46a:11. The first flag marks the red heifer rather than the calf whose neck is broken, the second that the animal pulled the load. Merely placing a bundle of sacks disqualifies the red heifer. The calf is disqualified only when it pulls; nothing disqualifies an animal that neither is a red heifer nor pulled. -/
namespace Talmud.SacksOnTheRedHeifer
open Catalog

def words : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "רב", "הניח", "עליה", "עודה", "של", "שקין", "פסולה", "ובעגלה", "עד", "שתמשוך", "מיתיבי", "עול", "אין", "לי", "אלא", "עול", "שאר", "עבודות", "מנין", "אמרת", "ק\"ו", "ומה", "עגלה", "שאין", "מום", "פוסל", "בה", "שאר", "עבודות", "פוסלות", "בה", "פרה", "שמום", "פוסל", "בה", "אינו", "דין", "ששאר", "עבודות", "פוסלין", "בה"]

abbrev invalid (redHeifer pulled : Bool) : Bool := redHeifer || pulled

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 4).take 3 = ["אמר", "רב", "הניח"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 6 = ["הניח", "עליה", "עודה", "של", "שקין", "פסולה"]) ∧
    (invalid true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 3 = ["ובעגלה", "עד", "שתמשוך"]) ∧
    (invalid false p = p ∧ (invalid r p = false ↔ r = false ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.SacksOnTheRedHeifer
