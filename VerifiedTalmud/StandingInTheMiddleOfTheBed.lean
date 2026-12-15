import VerifiedTalmud.Catalog
/-! 140b:4–5. Rav Ketina compared standing in the middle of a bed to standing on a woman’s stomach; the Gemara says it is not accepted, unlike Rav Ḥisda’s advice that follows. A bundle is a bundle at the same thickness, and length comes free: long stalks give more for the same number of bundles (modelled as double). -/
namespace Talmud.StandingInTheMiddleOfTheBed
open Catalog

def paragraph4 : List String := ["אמר", "רב", "קטינא", "העומד", "באמצע", "המטה", "כאילו", "עומד", "בכריסה", "של", "אשה", "ולאו", "מילתא", "היא"]
def paragraph5 : List String := ["ואמר", "רב", "חסדא", "בר", "בי", "רב", "דזבין", "ירקא", "ליזבין", "אריכא", "כישא", "כי", "כישא", "ואורכא", "ממילא"]

def words : List String := paragraph4 ++ paragraph5
abbrev buyLong (longStalks : Bool) (bundles : Nat) : Nat := if longStalks then bundles + bundles else bundles
abbrev accepted (p : Person) : Bool := !decide (p = «rav-ketina»)

def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((words.drop 1).take 2 = ["רב", "קטינא"]) else
  if p = «rav-chisda» then decide ((words.drop 15).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ketina» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 3 = ["ולאו", "מילתא", "היא"]) ∧
    (accepted «rav-ketina» = false ∧ accepted «rav-chisda» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-ketina» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 22).take 7 = ["ליזבין", "אריכא", "כישא", "כי", "כישא", "ואורכא", "ממילא"]) ∧
    (buyLong true n = n + n ∧ buyLong false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [buyLong]

end Talmud.StandingInTheMiddleOfTheBed
