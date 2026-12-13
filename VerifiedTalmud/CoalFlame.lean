import VerifiedTalmud.Catalog

namespace Talmud.CoalFlame
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 8:6:4.
MODELING: Only the blessing over a coal. Compare the crackling condition with an additional requirement of a detached or leaping flame. Treat these as independent observations, without claiming which combinations occur physically. -/

def broad (via source : Person) (crackle : Prop) :=
  via = «rav-chiya-b-ashi» ∧ source = «rav» ∧ crackle
def strict (via source : Person) (crackle leap : Prop) :=
  via = «rebbi-yohanan-from-karion» ∧ source = «rebbi-nahum-b-simai» ∧ crackle ∧ leap

theorem gap (c l : Prop) :
    broad «rav-chiya-b-ashi» «rav» c ∧
    ¬ strict «rebbi-yohanan-from-karion» «rebbi-nahum-b-simai» c l ↔ c ∧ ¬ l := by
  by_cases h : c <;> simp [broad,strict,h]

theorem coincidence (c l : Nat → Prop) :
    (∀ i, broad «rav-chiya-b-ashi» «rav» (c i) ↔
      strict «rebbi-yohanan-from-karion» «rebbi-nahum-b-simai» (c i) (l i)) ↔
    ∀ i, c i → l i := by
  simp only [broad,strict,true_and]
  exact ⟨fun h i a => ((h i).mp a).2,fun h i => ⟨fun a => ⟨a,h i a⟩,And.left⟩⟩

theorem insufficient :
    ¬ ∃ test : Prop → Prop, ∀ l, test True ↔
      strict «rebbi-yohanan-from-karion» «rebbi-nahum-b-simai» True l := by
  rintro ⟨test,h⟩
  have k := h False
  have t := h True
  simp [strict] at k t
  exact k t

end Talmud.CoalFlame
