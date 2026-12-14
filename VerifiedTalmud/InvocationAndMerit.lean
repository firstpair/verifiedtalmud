import VerifiedTalmud.Catalog

namespace Talmud.InvocationAndMerit
open Catalog

/- SOURCE: Berakhot 7b:1–3.
MODELING: Test Rav’s necessary-ground reading of Daniel’s prayer, assuming the invoked merit is grounded in Abraham's use of the title. Do not assume invocation suffices for an answer. -/

def reading (speaker petitioner ancestor : Person) (a m i : Prop) := speaker=rav ∧ petitioner=«daniel» ∧ ancestor=«abraham» ∧ (a → m) ∧ (m → i)

theorem dependence (answered : Prop) (merit : Prop) (invocation : Prop) : reading rav «daniel» «abraham» answered merit invocation → answered → merit ∧ invocation := by
  unfold reading at *
  grind

theorem noAutomaticAnswer  : ∀ a : Prop, reading rav «daniel» «abraham» a True True := by
  unfold reading at *
  grind

end Talmud.InvocationAndMerit
