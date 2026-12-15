import VerifiedTalmud.Catalog
/-! 19b:5–6. Rav Huna asks Rava (both named only in the English) about a vow to be a nazirite like Samson. The flag marks that such a naziriteship is cited in a baraita. Rava first says a nazirite like Samson is not taught; told that Rav Adda bar Ahava (left unnamed: two identical catalog entries) taught it, he answers: if it is taught, it is taught. -/
namespace Talmud.NaziriteLikeSamson
open Catalog

def paragraph5 : List String := ["אמר", "הריני", "נזיר", "שמשון", "מאי"]
def paragraph6 : List String := ["אמר", "ליה", "נזיר", "שמשון", "לא", "תניא", "אמר", "ליה", "והאמר", "רב", "אדא", "בר", "אהבה", "תניא", "נזיר", "שמשון", "אמר", "ליה", "אי", "תניא", "תניא"]

def words : List String := paragraph5 ++ paragraph6
abbrev taught (p : Person) (cited : Bool) : Bool := decide (p = «samson») && cited
abbrev answer (taught : Bool) : String := if taught then "if taught, taught" else "not taught"

def inPassage (p : Person) : Bool :=
  if p = «samson» then decide ((words.drop 3).take 1 = ["שמשון"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «samson» = true ∧
     (words.drop 0).take 5 = ["אמר", "הריני", "נזיר", "שמשון", "מאי"]) ∧
    (taught «samson» c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «samson» = true ∧
     (words.drop 21).take 5 = ["אמר", "ליה", "אי", "תניא", "תניא"]) ∧
    (answer true = "if taught, taught" ∧ answer false = "not taught") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteLikeSamson
