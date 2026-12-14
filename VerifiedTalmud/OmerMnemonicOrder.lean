import VerifiedTalmud.Catalog
/-! 65b:4. Number the entries of the mnemonic from one. The first entry, written with an abbreviated title, is not modeled. Each entry pairs a sage with a keyword. Three follow the first. -/
namespace Talmud.OmerMnemonicOrder
open Catalog

def words : List String := ["(של", "ר'", "אליעזר", "סופר", "רבי", "יהושע", "מונה", "רבי", "ישמעאל", "מעמר", "רבי", "יהודה", "למטה", "סימן)"]

abbrev position (p : Person) : Option Nat := if p = «rabbi-yehoshua-b-hananyah» then some 2 else if p = «rabbi-yishmael-b-elisha» then some 3 else if p = «rabbi-yehudah-b-ilai» then some 4 else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 1 = ["יהושע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 8).take 1 = ["ישמעאל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 9 = ["רבי", "יהושע", "מונה", "רבי", "ישמעאל", "מעמר", "רבי", "יהודה", "למטה"]) ∧
    (position «rabbi-yehoshua-b-hananyah» = some 2 ∧ position «rabbi-yishmael-b-elisha» = some 3 ∧ position «rabbi-yehudah-b-ilai» = some 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 1 = ["סימן)"]) ∧
    (k = 1 + 3 → k = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OmerMnemonicOrder
