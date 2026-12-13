import VerifiedTalmud.Person
import VerifiedTalmud.Muad
import VerifiedTalmud.KalVachomer

namespace Talmud.BavaKamma
/-- SOURCE: named positions in Mishnah Bava Kamma 2:4. -/
def MuadRule.speaker : MuadRule → Person
  | .yehuda => .yehuda
  | .meir => .meir

theorem rule_for_person (p : Person) (h : p = .meir ∨ p = .yehuda) :
    ∃ m : MuadRule, m.speaker = p ∧ ∀ n : MuadRule, n.speaker = p → n = m := by
  rcases h with rfl | rfl
  · exact ⟨.meir, rfl, by intro m; cases m <;> decide⟩
  · exact ⟨.yehuda, rfl, by intro m; cases m <;> decide⟩

/-- SOURCE: Mishnah Bava Kamma 2:5. The Sages are a collective. -/
def KerenInVictimDomain.speaker : KerenInVictimDomain → Option Person
  | .tarfon => some .tarfon
  | .sages => none

theorem named_full (p : Person) (o : Opinions) (v : Victim) (h : Harm)
    (hs : o.kerenInVictimDomain.speaker = some p) :
    p = .tarfon ∧ liability o ⟨.keren .tam, .victim, v, h⟩ = .full := by
  cases e : o.kerenInVictimDomain <;> simp [e, KerenInVictimDomain.speaker] at hs
  exact ⟨hs.symm, tarfon_victim_domain_full o v h e⟩
end Talmud.BavaKamma
