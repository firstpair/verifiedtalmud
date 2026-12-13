import VerifiedTalmud.Catalog
import VerifiedTalmud.LevirProfiles
/-! 74b:1–7. The Babylonian passage adds a qualification about joint action. Compare the two basic counts to Jerusalem Nedarim 10:5:1 without silently resolving the issue of joint or independent action. -/
namespace Talmud.LevirComparison
open Catalog

def recorded (p : Person) (n : Nat) := p = «rabbi-eliezer-b-hyrcanus» ∨ (n = 1 ∧ p = «rabbi-yehoshua-b-hananyah»)
def jointly (p : Person) (n : Nat) (cooperation : Prop) := recorded p n ∧ cooperation
theorem parallel (p : Person) (n : Nat) : recorded p n ↔ LevirProfiles.allows p n := by
  simp [recorded,LevirProfiles.allows,and_comm]
theorem distinguish (p : Person) (f : Prop) : jointly p 1 f ∧ ¬jointly p 2 f ↔ p = «rabbi-yehoshua-b-hananyah» ∧ f := by
  simp only [jointly,parallel]; have := LevirProfiles.split p; grind
theorem stillIdentifies (p q : Person) (hp : LevirProfiles.panel p) (hq : LevirProfiles.panel q)
    (one : jointly p 1 True ↔ jointly q 1 True)
    (two : jointly p 2 True ↔ jointly q 2 True) : p = q := by
  simp [jointly,parallel] at one two
  exact LevirProfiles.identify p q hp hq one two
theorem masked : jointly «rabbi-eliezer-b-hyrcanus» 1 False ↔ jointly «rabbi-akiva» 1 False := by simp [jointly]

end Talmud.LevirComparison
