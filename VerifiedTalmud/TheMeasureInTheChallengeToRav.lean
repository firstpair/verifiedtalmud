import VerifiedTalmud.Catalog
/-! 102a:21. The quotation of Rav continues on 102b. For a living kosher bird the answer combines some meat with sinews and bones in a common unit. The answer on 102b still requires a positive amount of flesh. -/
namespace Talmud.TheMeasureInTheChallengeToRav
open Catalog

def words : List String := ["תא", "שמע", "דאמר", "רב"]

abbrev threshold187 (meat sinew bone unit : Nat) := 0 < meat ∧ unit ≤ meat + sinew + bone

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["רב"]) else
  false

theorem textualCase (m s b u : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["תא", "שמע", "דאמר", "רב"]) ∧
    (0 < m → m < u → (threshold187 m s b u ↔ u - m ≤ s + b)) := by
  refine ⟨by decide, ?_⟩
  unfold threshold187
  omega

theorem consequence (s b u : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["תא", "שמע", "דאמר", "רב"]) ∧
    (¬ threshold187 0 s b u) := by
  refine ⟨by decide, ?_⟩
  unfold threshold187
  omega

end Talmud.TheMeasureInTheChallengeToRav
