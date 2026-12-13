import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 15:3:6. Ezra asks what newly becomes permitted. Samuel, Berekhiah’s brother, points to rinsing. Yose limits the time and Abun suggests prayer.
MODEL: Test the two proposed grounds and the availability of a medium separately.
-/
namespace Talmud.HavdalahGain
open Catalog

def gain (v : Person) (beforeNow afterNow : Prop) :=
  v = «rabbi-ezra» ∧ ¬ beforeNow ∧ afterNow

def rinse (speaker : Person) (now start : Nat) :=
  speaker = «rebbi-samuel-the-brother-of-rebbi-berekhiah» ∧ start ≤ now

def medium (v : Person) (cupLight prayer : Prop) :=
  cupLight ∨ (v = «rabbi-abun-jerusalem» ∧ prayer)

theorem fats (allowed : Prop) : ¬ gain «rabbi-ezra» True allowed := by
  simp [gain]

theorem afternoon (n m : Nat) (p : Prop) :
    (gain «rabbi-ezra» False (rinse «rebbi-samuel-the-brother-of-rebbi-berekhiah» n m) ∧
     medium «rabbi-abun-jerusalem» False p) ↔ (m ≤ n ∧ p) := by
  simp [gain, rinse, medium]

theorem firstTime (m n : Nat) (p : Prop)
    (ok : gain «rabbi-ezra» False (rinse «rebbi-samuel-the-brother-of-rebbi-berekhiah» n m) ∧
      medium «rabbi-abun-jerusalem» False p)
    (early : ∀ k, k<n → ¬ rinse «rebbi-samuel-the-brother-of-rebbi-berekhiah» k m) :
    n=m := by
  have h := (afternoon n m p).mp ok
  specialize early m
  simp [rinse] at early
  omega

end Talmud.HavdalahGain
