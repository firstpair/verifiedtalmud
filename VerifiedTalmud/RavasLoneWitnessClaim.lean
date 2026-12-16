import VerifiedTalmud.Catalog
/-! 66a:17. Rava introduces his argument on 66b against reliance on a lone witness in matters of forbidden relations. The predicate identifies that specific objection. Other grounds for rejecting testimony remain outside this argument. -/
namespace Talmud.RavasLoneWitnessClaim
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev insufficient212 (relations : Bool) (witnesses : Nat) := relations = true ∧ witnesses = 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (insufficient212 true 1 ∧ ¬ insufficient212 false 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (1 < n → ¬ insufficient212 true n) := by
  refine ⟨by decide, ?_⟩
  unfold insufficient212
  omega

end Talmud.RavasLoneWitnessClaim
