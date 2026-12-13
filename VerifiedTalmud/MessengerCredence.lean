import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 11:4:3. Tanhum bar Hiyya's analogy of the two envoys contrasts a required royal credential with an instruction to believe even without one.
MODEL: a missing credential blocks one envoy. Presentation need not be sufficient. This is a test of the parable, not real-world authentication.
-/
namespace Talmud.MessengerCredence
open Catalog

def faithful (v : Person) (prophet elder : Prop → Prop) :=
  v = «rabbi-tanchum-b-chiya» ∧ (∀ sign, prophet sign → sign) ∧
  (∀ sign, elder sign)

theorem strict (p e : Prop → Prop) (r : faithful «rabbi-tanchum-b-chiya» p e) :
    (∀ s, p s → e s) ∧ ¬(∀ s, e s → p s) := by
  exact ⟨fun s _ => r.2.2 s, fun h => r.2.1 False (h False (r.2.2 False))⟩

theorem conditionalConverse (p e : Prop → Prop) (r : faithful «rabbi-tanchum-b-chiya» p e) :
    (∀ s, (e s ∧ ¬p s) ↔ ¬s) ↔ (∀ s, s → p s) := by
  unfold faithful at r
  grind

theorem notSufficient :
    ∃ p e, faithful «rabbi-tanchum-b-chiya» p e ∧ ¬p True := by
  exact ⟨fun _ => False,fun _ => True,by simp [faithful]⟩

end Talmud.MessengerCredence
