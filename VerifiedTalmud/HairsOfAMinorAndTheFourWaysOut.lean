import VerifiedTalmud.Catalog
/-! 16b:2–3. The flag selects Rabbi Yosei son of Rabbi Yehuda; the number is the age at which the hairs are still present. At thirteen and a day all agree. Rav Sheshet cites Rabbi Shimon, taken as Rabbi Shimon bar Yoḥai. Both leave after six years and at the Jubilee; signs apply only to the maidservant and ear-piercing only to the manservant. -/
namespace Talmud.HairsOfAMinorAndTheFourWaysOut
open Catalog

def paragraph2 : List String := ["דתניא", "בן", "תשע", "שנים", "שהביא", "שתי", "שערות", "שומא", "מבן", "ט'", "שנים", "ויום", "אחד", "עד", "בן", "י\"ב", "שנה", "ויום", "אחד", "ועודן", "בו", "שומא", "ר'", "יוסי", "בר'", "יהודה", "אומר", "סימן", "בן", "י\"ג", "שנה", "ויום", "אחד", "דברי", "הכל", "סימן"]
def paragraph3 : List String := ["מתיב", "רב", "ששת", "ר'", "שמעון", "אומר", "ד'", "מעניקים", "להם", "ג'", "באיש", "וג'", "באשה", "ואי", "אתה", "יכול", "לומר", "ד'", "באחד", "לפי", "שאין", "סימנים", "באיש", "ואין", "רציעה", "באשה"]

def words : List String := paragraph2 ++ paragraph3
abbrev isSign (yby : Bool) (ageStillPresent : Nat) : Bool := decide (ageStillPresent ≥ 13) || (yby && decide (ageStillPresent ≥ 12))
abbrev waysOut (signs piercing : Bool) : Nat := 2 + (if signs then 1 else 0) + (if piercing then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 23).take 1 = ["יוסי"]) else
  if p = «rav-sheshet» then decide ((words.drop 38).take 1 = ["ששת"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 40).take 1 = ["שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 3 = ["ועודן", "בו", "שומא"]) ∧
    (isSign false 12 = false ∧ isSign true 12 = true ∧ isSign false 13 = true ∧ isSign true 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 56).take 6 = ["שאין", "סימנים", "באיש", "ואין", "רציעה", "באשה"]) ∧
    (waysOut false true = 3 ∧ waysOut true false = 3 ∧ waysOut true true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HairsOfAMinorAndTheFourWaysOut
