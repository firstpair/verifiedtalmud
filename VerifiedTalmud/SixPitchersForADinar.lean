import VerifiedTalmud.Catalog
/-! 40a:19. A barrel held forty-eight pitchers and sold for six dinars, eight pitchers to the dinar; a buyer of k barrels paid for 48k pitchers 6k dinars. He sold six pitchers for a dinar, so a barrel brought him eight dinars against six paid, a margin he leaves for the losses. For k barrels he received 8k. -/
namespace Talmud.SixPitchersForADinar
open Catalog

def words : List String := ["באתריה", "דרב", "יהודה", "רמו", "ארבעים", "ותמני", "כוזי", "בדנא", "אזיל", "דנא", "בשיתא", "זוזי", "פריס", "רב", "יהודה", "שיתא", "שיתא", "בזוזא"]

abbrev perDinar (jugs price : Nat) : Nat := jugs / price

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["באתריה", "דרב", "יהודה"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 9 = ["רמו", "ארבעים", "ותמני", "כוזי", "בדנא", "אזיל", "דנא", "בשיתא", "זוזי"]) ∧
    (perDinar 48 6 = 8 ∧ 48 * k = 8 * (6 * k)) := by
  refine ⟨by decide, ?_⟩
  unfold perDinar
  omega

theorem consequence (k : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 6 = ["פריס", "רב", "יהודה", "שיתא", "שיתא", "בזוזא"]) ∧
    (perDinar 48 6 - 6 = 2 ∧ 6 * (8 * k) = 48 * k) := by
  refine ⟨by decide, ?_⟩
  unfold perDinar
  omega

end Talmud.SixPitchersForADinar
