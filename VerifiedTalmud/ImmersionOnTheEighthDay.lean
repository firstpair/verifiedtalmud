import VerifiedTalmud.Catalog
/-! 67b:6–7. The enactments moved immersion from the night after the seventh day to the eighth day. Count Narash and Papunya in the first paragraph, Pumbedita and Meḥoza in the second. Rav Idi of Narash is not linked to a catalog entry. -/
namespace Talmud.ImmersionOnTheEighthDay
open Catalog

def paragraph6 : List String := ["אתקין", "רב", "אידי", "בנרש", "למטבל", "ביומא", "דתמניא", "משום", "אריותא", "רב", "אחא", "בר", "יעקב", "בפפוניא", "משום", "גנבי"]
def paragraph7 : List String := ["רב", "יהודה", "בפומבדיתא", "משום", "צנה", "רבא", "במחוזא", "משום", "אבולאי"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 9).take 5 = ["רב", "אחא", "בר", "יעקב", "בפפוניא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 3 = ["רב", "יהודה", "בפומבדיתא"]) else
  if p = «rava» then decide ((words.drop 21).take 2 = ["רבא", "במחוזא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["למטבל", "ביומא", "דתמניא"]) ∧
    (n = 7 → n + 1 = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 4 = ["רבא", "במחוזא", "משום", "אבולאי"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ImmersionOnTheEighthDay
