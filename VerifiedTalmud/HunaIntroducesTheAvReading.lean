import VerifiedTalmud.Catalog
import VerifiedTalmud.TheBurdenOfTheNewMoonOfAv
/-! 31a:19. Join the speaker at the end of 31a to the opening of 31b. The special reading concerns the new moon of Av on Shabbat. The test imported from 31b identifies this particular case. It leaves the choice of readings for other months open. -/
namespace Talmud.HunaIntroducesTheAvReading
open Catalog

def words : List String := ["אמר", "רב", "הונא"]

abbrev haftarah1331 := Talmud.TheBurdenOfTheNewMoonOfAv.reading701
abbrev text1331 := Talmud.TheBurdenOfTheNewMoonOfAv.words

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "הונא"]) ∧
    (text1331.take 7 = ["ראש","חדש","אב","שחל","להיות","בשבת","מפטירין"] ∧ haftarah1331 true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (av : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 1).take 2 = ["רב", "הונא"]) ∧
    (haftarah1331 av true true = true ↔ av = true) := by
  refine ⟨by decide, ?_⟩
  cases av <;> decide

end Talmud.HunaIntroducesTheAvReading
