import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 6:6:3. Rabban Simeon ben Gamliel reports a cause distinction at 6:6:1 and a timing distinction in 6:6:3. The discussion applies the latter when the cause is uncertain.
MODEL: keep known cause and unresolved evidence separate. The timing test is applied only in the unresolved branch.
-/
namespace Talmud.TimingAndCause
open Catalog

def accept (v : Person) (known intentional immediate : Prop) :=
  v = «rabban-shimon-b-gamliel-(ii)» ∧
    ((known ∧ intentional) ∨ (¬known ∧ immediate))

theorem sensitivity (k a : Prop) :
    ¬(accept «rabban-shimon-b-gamliel-(ii)» k a True ↔
      accept «rabban-shimon-b-gamliel-(ii)» k a False) ↔ ¬k := by
  simp [accept]
  grind

theorem revision (a t : Prop) :
    ¬(accept «rabban-shimon-b-gamliel-(ii)» False a t ↔
      accept «rabban-shimon-b-gamliel-(ii)» True a t) ↔ ¬(a ↔ t) := by
  simp [accept]
  grind

theorem noProofOfIntent :
    ∃ a, accept «rabban-shimon-b-gamliel-(ii)» False a True ∧
      ¬accept «rabban-shimon-b-gamliel-(ii)» True a True := by
  exact ⟨False,by simp [accept]⟩

end Talmud.TimingAndCause
