import VerifiedTalmud.Catalog
/-! 43b:13. Model depths and readings in discrete units. If a decoding rule recovers each depth, equal readings force equal depths. No particular optical construction is assumed. For readings actually produced by the tube, any two successful decoders must agree. This leaves unused readings unconstrained. -/
namespace Talmud.DeterminingDepthFromTheTube
open Catalog

def words : List String := ["הרוצה", "לידע", "כמה", "עומקו", "של", "גיא", "מביא", "שפופרת", "ומביט", "בה", "וידע", "כמה", "עומקו", "של", "גיא"]

abbrev calibrated167 (read depth : Nat → Nat) := ∀ d, depth (read d) = d

theorem textualCase (r f : Nat → Nat) (a b : Nat) :
    ((words.drop 6).take 9 = ["מביא", "שפופרת", "ומביט", "בה", "וידע", "כמה", "עומקו", "של", "גיא"]) ∧
    (calibrated167 r f → r a = r b → a = b) := by
  refine ⟨by decide, ?_⟩
  intro h e
  exact (h a).symm.trans ((congrArg f e).trans (h b))

theorem consequence (r f g : Nat → Nat) (d : Nat) :
    ((words.drop 0).take 6 = ["הרוצה", "לידע", "כמה", "עומקו", "של", "גיא"] ∧
     (words.drop 10).take 5 = ["וידע", "כמה", "עומקו", "של", "גיא"]) ∧
    (calibrated167 r f → calibrated167 r g → f (r d) = g (r d)) := by
  refine ⟨by decide, ?_⟩
  intro h k
  exact (h d).trans (k d).symm

end Talmud.DeterminingDepthFromTheTube
