import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:9:4–8.
MODEL: The ship is a reported decision, not a universal sampling rule.
For the shape argument count classification errors without assuming any
biological rule. Treat the salt alternatives as rules for two colors.
-/

namespace Talmud.FishEvidence
open Catalog

def ship (reporter authority : Person) (total clear released : Nat) : Prop :=
  reporter = «rabbi-elazar-b-pedat» ∧ authority = «rabbi-chanina-b-chama» ∧
  300 < total ∧ clear = 1 ∧ released = total

theorem localDifference (n c r : Nat)
    (h : ship «rabbi-elazar-b-pedat» «rabbi-chanina-b-chama» n c r) :
    r-c ≥ 300 ∧ 300*c < r := by
  unfold ship at h
  omega

theorem noUpperBound (k : Nat) :
    ∃ n c r, ship «rabbi-elazar-b-pedat» «rabbi-chanina-b-chama» n c r ∧ r-c > k := by
  exact ⟨k+301,1,k+301,⟨rfl,rfl,by omega,rfl,rfl⟩,by omega⟩

/-- A confusion matrix. 'missed' counts permitted specimens rejected;
    'falseAccepts' counts prohibited specimens accepted. -/
def test (claimant critic : Person) (actual accepted missed falseAccepts : Nat) : Prop :=
  claimant = «rebbi-nathan-b-abba» ∧ critic = «shmuel-(amora)» ∧
  1 ≤ missed ∧ missed ≤ actual ∧ accepted = actual - missed + falseAccepts

theorem shapeFails (a b m u : Nat) (h : test «rebbi-nathan-b-abba» «shmuel-(amora)» a b m u) :
    (b ≥ a ↔ u ≥ m) ∧ (b = a ↔ u = m) := by
  unfold test at h
  omega

theorem oppositeError (a b m u : Nat) (h : test «rebbi-nathan-b-abba» «shmuel-(amora)» a b m u)
    (hb : a ≤ b) : 0 < u := by
  have := (shapeFails a b m u h).1.mp hb
  unfold test at h
  omega

theorem warningNotEntailment (n : Nat) (hn : n > 0) :
    test «rebbi-nathan-b-abba» «shmuel-(amora)» n (n-1) 1 0 ∧
    test «rebbi-nathan-b-abba» «shmuel-(amora)» n n 1 1 := by
  simp [test]
  omega

def salt (reporter source : Person) (black white : Nat) : Prop :=
  reporter = «rabbi-hananiah-b-gamaliel» ∧ source = «rebbi-jehudah-b-gamliel» ∧
  black = 0 ∧ white = 0

theorem cautiousIntersection (b w : Nat) :
    salt «rabbi-hananiah-b-gamaliel» «rebbi-jehudah-b-gamliel» b w ↔
    ∀ rejectBlack : Bool, (if rejectBlack then b else w) = 0 := by
  simp [salt]
  omega

theorem distinguishingLot (b w : Nat) :
    (¬ salt «rabbi-hananiah-b-gamaliel» «rebbi-jehudah-b-gamliel» b w ∧
      (b = 0 ∨ w = 0)) ↔ b+w > 0 ∧ min b w = 0 := by
  simp [salt]
  omega

end Talmud.FishEvidence
