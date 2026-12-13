import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 9:7:2. Yose ben Yannai and Shaul ben Barukh are examples
in the question, not authorities. The witness-dependent model uses the
larger signature per the translator's note 112. No signature size is given.
-/

namespace Talmud.SignatureDistances
open Catalog

def passes (line gap : Nat) : Prop := gap < 2 * line

theorem disagreement (small large gap : Nat) :
    (passes large gap ∧ ¬passes small gap) ↔ 2 * small ≤ gap ∧ gap < 2 * large := by
  unfold passes
  omega

theorem identifyScale (a b : Nat) :
    (∀ d, passes a d ↔ passes b d) ↔ a = b := by
  constructor
  · intro h
    have ha := h (2*a)
    have hb := h (2*b)
    unfold passes at ha hb
    omega
  · rintro rfl _
    exact Iff.rfl

def common (height : Person → Nat) (a b : Person) (gap : Nat) :=
  passes (max (height a) (height b)) gap

theorem eitherSufficient (height : Person → Nat) (shaul : Person) (d : Nat) :
    common height «yose-b-yannai» shaul d ↔
      passes (height «yose-b-yannai») d ∨ passes (height shaul) d := by
  unfold common passes
  omega

theorem relabeling (height : Person → Nat) (shaul : Person) (d : Nat) :
    common height «yose-b-yannai» shaul d ↔
    common height shaul «yose-b-yannai» d := by
  unfold common
  rw [Nat.max_comm]

theorem largerCanMatter (height : Person → Nat) (shaul : Person)
    (h : height «yose-b-yannai» < height shaul) :
    common height «yose-b-yannai» shaul (2*height «yose-b-yannai») ∧
    ¬ passes (height «yose-b-yannai») (2*height «yose-b-yannai») := by
  rw [eitherSufficient]
  unfold passes
  omega

end Talmud.SignatureDistances
