import VerifiedTalmud.Catalog
/-! 119b:10. DILEMMA Formalize the two alternatives in the daughters’ plea to Moses. The argument is reported by Rabbi Samuel bar Rav Isaac. -/
namespace Talmud.DaughtersArgument
open Catalog

def plea (reporter judge : Person) (counts inherit levirate : Prop) :=
  reporter = «rabbi-shmuel-b-yitzhak» ∧ judge = «moses» ∧ (counts → inherit) ∧ (¬counts → levirate)

theorem dilemma (c i l : Prop) (h : plea «rabbi-shmuel-b-yitzhak» «moses» c i l) : i ∨ l := by
  by_cases e : c
  · exact .inl (h.2.2.1 e)
  · exact .inr (h.2.2.2 e)

theorem converse (i l : Prop) :
    (∃ c, plea «rabbi-shmuel-b-yitzhak» «moses» c i l) ↔ i ∨ l := by
  constructor
  · rintro ⟨c,h⟩
    exact dilemma c i l h
  · rintro (a|b)
    · exact ⟨True,rfl,rfl,fun _ => a,fun hn => False.elim (hn trivial)⟩
    · exact ⟨False,rfl,rfl,False.elim,fun _ => b⟩

end Talmud.DaughtersArgument
