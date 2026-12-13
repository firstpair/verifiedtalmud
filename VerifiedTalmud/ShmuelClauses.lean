import VerifiedTalmud.Damages
import VerifiedTalmud.Catalog

namespace Talmud.ShmuelClauses
open Catalog
set_option autoImplicit false

open BavaKamma

def sameAward (o : Opinions) (v : Victim) (h : Harm) :=
  liability o ⟨.keren .tam, .victim, v, h⟩ = liability o ⟨.keren .muad, .victim, v, h⟩

def clauses (reader later : Person) (a b : Opinions) (v : Victim) (h : Harm) :=
  reader = «shmuel-(amora)» ∧ later = «rabbi-tarfon» ∧ ¬sameAward a v h ∧ sameAward b v h

theorem independent (a b : Opinions) (v w : Victim) (h k : Harm) :
    clauses «shmuel-(amora)» «rabbi-tarfon» a b v h ↔
    clauses «shmuel-(amora)» «rabbi-tarfon» a b w k := by
  simp only [clauses,sameAward,mishnah_1_4_is_tarfon]

theorem necessary_change (a b : Opinions) (v : Victim) (h : Harm)
    (x : clauses «shmuel-(amora)» «rabbi-tarfon» a b v h) :
    a.kerenInVictimDomain ≠ b.kerenInVictimDomain := by
  simp only [clauses,sameAward,mishnah_1_4_is_tarfon] at x
  grind

theorem consistency (v : Victim) (h : Harm) :
    clauses «shmuel-(amora)» «rabbi-tarfon» halakha
      {halakha with kerenInVictimDomain := .tarfon} v h := by
  simp [clauses,sameAward,mishnah_1_4_is_tarfon,halakha]

end Talmud.ShmuelClauses
