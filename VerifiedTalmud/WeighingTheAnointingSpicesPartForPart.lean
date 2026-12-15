import VerifiedTalmud.Catalog
/-! 5a:26. Abaye answers that the Torah wrote “part for part”, an exact weighing; on his view the excess must be zero. The excess is a free number of weight units. The flags mark Abaye’s claim that the weighing is exact and Rav Yehuda’s statement that the Holy One knows the tipping excesses, implying an excess exists. The challenge stands only when both hold. -/
namespace Talmud.WeighingTheAnointingSpicesPartForPart
open Catalog

def words : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "כשהוא", "שוקל", "בהכרע", "הוא", "שוקל", "או", "עין", "בעין", "הוא", "שוקל", "אמר", "ליה", "רחמנא", "כתב", "בד", "בבד", "ואת", "אמרת", "בהכרע", "והאמר", "רב", "יהודה", "הקב\"ה", "יודע", "הכרעות", "אלמא", "דאית", "בהו", "הכרע"]

abbrev weighing (excess : Nat) (abayeView : Bool) : Bool := if abayeView then decide (excess = 0) else true
abbrev contradicts (abayeExact yehudaExcess : Bool) : Bool := abayeExact && yehudaExcess

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 4).take 1 = ["לאביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 25).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (e : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 4 = ["רחמנא", "כתב", "בד", "בבד"]) ∧
    (weighing e true = true ↔ e = 0) := by
  refine ⟨by decide, ?_⟩
  simp [weighing]

theorem consequence (a y : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 24).take 3 = ["והאמר", "רב", "יהודה"]) ∧
    (contradicts a y = true ↔ a = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases y <;> decide

end Talmud.WeighingTheAnointingSpicesPartForPart
