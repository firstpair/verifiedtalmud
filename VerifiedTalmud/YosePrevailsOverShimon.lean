import VerifiedTalmud.Catalog
/-! 46b:9. Rank the three sages by whose opinion prevails in a dispute. Rav Asi presupposes that Rabbi Yose prevails over Rabbi Yehuda. This restates the a fortiori step as an impossibility. -/
namespace Talmud.YosePrevailsOverShimon
open Catalog

def words : List String := ["אמר", "רב", "אסי", "אף", "אני", "לומד", "רבי", "יוסי", "ור'", "שמעון", "הלכה", "כרבי", "יוסי", "דאמר", "רבי", "אבא", "אמר", "רבי", "יוחנן", "רבי", "יהודה", "ורבי", "שמעון", "הלכה", "כר'", "יהודה", "השתא", "במקום", "רבי", "יהודה", "ליתא", "במקום", "רבי", "יוסי", "מיבעיא"]

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 2).take 1 = ["אסי"]) else
  if p = «rabbi-abba» then decide ((words.drop 15).take 1 = ["אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 1 = ["יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 1 = ["שמעון"]) else
  false

theorem textualCase (s y j : Nat) :
    (inPassage «rav-assi» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 5 = ["רבי", "יהודה", "ורבי", "שמעון", "הלכה"]) ∧
    (s < y → y < j → s < j) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s y j : Nat) :
    (inPassage «rav-assi» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 9 = ["השתא", "במקום", "רבי", "יהודה", "ליתא", "במקום", "רבי", "יוסי", "מיבעיא"]) ∧
    (s < y → y < j → ¬ j ≤ s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YosePrevailsOverShimon
