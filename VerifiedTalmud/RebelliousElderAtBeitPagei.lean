import VerifiedTalmud.Catalog
/-! 45a:9. The flags mark that the Sanhedrin sat in its chamber and that the elder rebelled. The baraita, cited in support of Rav Yosef, holds that a rebellion away from the chamber does not count. Same flags. The place causes it: the rebellion is a rebellion exactly when it occurs in the chamber. -/
namespace Talmud.RebelliousElderAtBeitPagei
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "יוסף", "מצאן", "אבית", "פגי", "והמרה", "עליהן", "כגון", "שיצאו", "למדידת", "עגלה", "או", "להוסיף", "על", "העיר", "ועל", "העזרות", "יכול", "תהא", "המראתו", "המראה", "ת\"ל", "וקמת", "ועלית", "מלמד", "שהמקום", "גורם"]

abbrev rebellionCounts (inChamber rebelled : Bool) : Bool := inChamber && rebelled

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 5 = ["מצאן", "אבית", "פגי", "והמרה", "עליהן"]) ∧
    (rebellionCounts c r = true → c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (c r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 26).take 3 = ["מלמד", "שהמקום", "גורם"]) ∧
    (rebellionCounts c r = true ↔ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

end Talmud.RebelliousElderAtBeitPagei
