import VerifiedTalmud.Catalog
/-! 73b:8–9. The flags record an act of gathering and whether the material grows from the ground. Salt from a salt pool does not. Three acts are counted as one category of labor. -/
namespace Talmud.GatheringSaltDispute
open Catalog

def paragraph8 : List String := ["והמעמר:", "אמר", "רבא", "האי", "מאן", "דכניף", "מילחא", "ממלחתא", "חייב", "משום", "מעמר", "אביי", "אמר", "אין", "עימור", "אלא", "בגידולי", "קרקע:"]
def paragraph9 : List String := ["והדש:", "תנא", "הדש", "והמנפץ", "והמנפט", "כולן", "מלאכה", "אחת", "הן:"]

def words : List String := paragraph8 ++ paragraph9
abbrev ravaLiable (gathers _fromSoil : Bool) := gathers
abbrev abayeLiable (gathers fromSoil : Bool) := gathers && fromSoil

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 5 = ["אין", "עימור", "אלא", "בגידולי", "קרקע:"]) ∧
    (ravaLiable g s ≠ abayeLiable g s ↔ g = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (n k : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 7 = ["הדש", "והמנפץ", "והמנפט", "כולן", "מלאכה", "אחת", "הן:"]) ∧
    (n = 3 → k = 1 → n - k = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GatheringSaltDispute
