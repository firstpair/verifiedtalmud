import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 49a:20. Number the nicknames in the order given. Positions count from zero in the order of the paragraph. -/
namespace Talmud.FourNicknames
open Catalog

def words : List String := ["מאי", "היא", "אמר", "אביי", "קרו", "ליה", "בר", "מחים", "תנורי", "רבא", "אמר", "בר", "מרקיד", "בי", "כובי", "רב", "פפא", "אמר", "בר", "מלחיך", "פינכי", "רב", "שמעיה", "אמר", "בר", "מך", "רבע:"]

abbrev nickname (p : Person) : Option Nat := if p = «abaye» then some 0 else if p = «rava» then some 1 else if p = «rav-pappa» then some 2 else if p = «rav-shemaya» then some 3 else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 16).take 1 = ["פפא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((words.drop 21).take 2 = ["רב", "שמעיה"]) else
  false

theorem textualCase  :
    (participant «rav-shemaya» = true ∧
     nickname «rav-shemaya» = some 3 ∧
     [nickname «abaye», nickname «rava», nickname «rav-pappa», nickname «rav-shemaya»].Nodup) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 7 = ["אמר", "אביי", "קרו", "ליה", "בר", "מחים", "תנורי"]) ∧
    (nickname «abaye» ≠ nickname «rava» ∧ nickname «rava» ≠ nickname «rav-pappa» ∧ nickname «abaye» ≠ nickname «rav-pappa»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-shemaya» = true ∧
     nickname «rav-shemaya» = some 3 ∧
     [nickname «abaye», nickname «rava», nickname «rav-pappa», nickname «rav-shemaya»].Nodup) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 9).take 12 = ["רבא", "אמר", "בר", "מרקיד", "בי", "כובי", "רב", "פפא", "אמר", "בר", "מלחיך", "פינכי"]) ∧
    (nickname «abaye» = some 0 ∧ nickname «rav-pappa» = some 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourNicknames
