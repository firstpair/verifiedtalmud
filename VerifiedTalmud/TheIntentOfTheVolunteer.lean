import VerifiedTalmud.Catalog
/-! 73a:16. As explained on 73b, the voluntary peace offering in this case is treated as a burnt offering. The entire amount goes to the altar. The argument on 73b attributes complete dedication to the gentile donor. Given conservation of the total, any positive share for eating would reduce the altar portion. -/
namespace Talmud.TheIntentOfTheVolunteer
open Catalog

def words : List String := ["אמר", "רב", "הונא"]

abbrev shares289 (total : Nat) := (total,0)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "הונא"]) ∧
    (shares289 n = (n,0)) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (a e n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "הונא"]) ∧
    (a + e = n → 0 < e → a < (shares289 n).1) := by
  refine ⟨by decide, ?_⟩
  simp <;> omega

end Talmud.TheIntentOfTheVolunteer
