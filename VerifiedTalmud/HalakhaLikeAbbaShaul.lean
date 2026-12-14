import VerifiedTalmud.Catalog
/-! 39a:20. Link 1 is the source, link 2 the one who reports it. He turns to the transmitter, not to Rabbi Yehoshua ben Levi. -/
namespace Talmud.HalakhaLikeAbbaShaul
open Catalog

def words : List String := ["אמר", "רבי", "יעקב", "בר", "אידי", "א\"ר", "יהושע", "בן", "לוי", "הלכה", "כאבא", "שאול", "אמר", "ליה", "רבי", "זירא", "לרבי", "יעקב", "בר", "אידי"]

abbrev chain (n : Nat) : Option Person := if n = 1 then some «rabbi-yehoshua-b-levi» else if n = 2 then some «rabbi-yaakov-b-idi» else none
abbrev addresses (speaker : Person) : Option Person := if speaker = «rav-zera» then some «rabbi-yaakov-b-idi» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 2).take 3 = ["יעקב", "בר", "אידי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «abba-shaul» then decide ((words.drop 11).take 1 = ["שאול"]) else
  if p = «rav-zera» then decide ((words.drop 15).take 1 = ["זירא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבי", "יעקב", "בר", "אידי"] ∧
     (words.drop 9).take 3 = ["הלכה", "כאבא", "שאול"]) ∧
    (chain 1 = some «rabbi-yehoshua-b-levi» ∧ chain 2 = some «rabbi-yaakov-b-idi» ∧ chain 3 = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 12).take 8 = ["אמר", "ליה", "רבי", "זירא", "לרבי", "יעקב", "בר", "אידי"]) ∧
    (addresses «rav-zera» = some «rabbi-yaakov-b-idi» ∧ chain 2 = addresses «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaLikeAbbaShaul
