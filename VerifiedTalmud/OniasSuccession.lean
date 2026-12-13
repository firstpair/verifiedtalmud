import VerifiedTalmud.Catalog
/-! 6:3:7. SOURCE competing narratives after Simeon the Just. Only the two roles of Onias, not his brother’s uncertain name or a historical appointment. -/
namespace Talmud.OniasSuccession
open Catalog

def narrative (teacher prior candidate : Person) (appointed jealous : Prop) :=
  prior = «shimon-hatzaddik» ∧ candidate = «חוניו» ∧ ((teacher = «rabbi-meir» ∧ appointed ∧ ¬ jealous) ∨
    (teacher = «rabbi-yehudah-b-ilai» ∧ ¬ appointed ∧ jealous))

theorem roles (t : Person) (a j : Prop) (h : narrative t «shimon-hatzaddik» «חוניו» a j) :
    (a ↔ ¬ j) ∧ (a ↔ t = «rabbi-meir») ∧ (j ↔ t = «rabbi-yehudah-b-ilai») := by
  have n : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold narrative at h
  grind

theorem alternatives (a j : Prop) :
    narrative «rabbi-meir» «shimon-hatzaddik» «חוניו» a j ↔ narrative «rabbi-yehudah-b-ilai» «shimon-hatzaddik» «חוניו» j a := by
  have n : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [narrative,n,Ne.symm n,and_comm]

theorem distinguish (a j k : Prop) :
    ¬ (narrative «rabbi-meir» «shimon-hatzaddik» «חוניו» a j ∧ narrative «rabbi-yehudah-b-ilai» «shimon-hatzaddik» «חוניו» a k) := by
  have n : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [narrative,n,Ne.symm n]
  grind

end Talmud.OniasSuccession
