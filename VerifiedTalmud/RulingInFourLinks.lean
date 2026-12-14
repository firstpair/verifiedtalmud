import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24b:6. Number the four men in the order named: Rav Giddel bar Menashya, Rav, Rabbi Yehuda and Rabbi Yishmael. Each odd-numbered man cites the next. Count two amoraim and two tannaim. -/
namespace Talmud.RulingInFourLinks
open Catalog

def words : List String := ["אמר", "רב", "גידל", "בר", "מנשיא", "אמר", "רב", "הלכה", "כרבי", "יהודה", "שאמר", "משום", "רבי", "ישמעאל"]

abbrev source (speaker : Nat) : Nat := speaker + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel-b-menashya» then decide ((words.drop 2).take 3 = ["גידל", "בר", "מנשיא"]) else
  if p = «rav» then decide ((words.drop 4).take 3 = ["מנשיא", "אמר", "רב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["כרבי", "יהודה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 12).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-giddel-b-menashya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 3 = ["הלכה", "כרבי", "יהודה"]) ∧
    (source 1 = 2 ∧ source 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a t : Nat) :
    (inPassage «rav-giddel-b-menashya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 4 = ["שאמר", "משום", "רבי", "ישמעאל"]) ∧
    (a = 2 → t = 2 → a + t = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RulingInFourLinks
