import VerifiedTalmud.Catalog
/-! 54b:9. The units are abstract: a hole is compared with the coin measure. “Like a sela” means more than a sela; a hole exactly a sela does not disqualify. Likewise more than an issar; a hole exactly an issar does not disqualify. -/
namespace Talmud.MoreThanASela
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "כסלע", "כיתר", "מכסלע", "כאיסר", "כיתר", "מכאיסר"]

abbrev disqualifies (measure hole : Nat) : Bool := decide (measure < hole)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 3 = ["כסלע", "כיתר", "מכסלע"]) ∧
    (disqualifies 4 5 = true ∧ disqualifies 4 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 3 = ["כאיסר", "כיתר", "מכאיסר"]) ∧
    (disqualifies 1 2 = true ∧ disqualifies 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoreThanASela
