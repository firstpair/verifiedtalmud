import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 53b:11. Count Rav Yehuda, Rava and Abaye as one each. Number the sages and the houses in the order named, so that Rav Yehuda and the house of Adda the attendant are both 1. -/
namespace Talmud.ThreeHostsThreeSages
open Catalog

def words : List String := ["רב", "יהודה", "מברך", "אדבי", "אדא", "דיילא", "רבא", "מברך", "אדבי", "גוריא", "בר", "חמא", "אביי", "מברך", "אדבי", "בר", "אבוה"]

abbrev blessesAt (sage house : Nat) : Bool := sage == house

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["רב", "יהודה", "מברך"]) else
  if p = «adda-the-attendant» then decide ((words.drop 4).take 2 = ["אדא", "דיילא"]) else
  if p = «rava» then decide ((words.drop 6).take 2 = ["רבא", "מברך"]) else
  if p = «abaye» then decide ((words.drop 12).take 2 = ["אביי", "מברך"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «adda-the-attendant» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["מברך", "אדבי", "אדא", "דיילא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «adda-the-attendant» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 6 = ["רבא", "מברך", "אדבי", "גוריא", "בר", "חמא"]) ∧
    (blessesAt 1 1 = true ∧ blessesAt 2 2 = true ∧ blessesAt 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeHostsThreeSages
