import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:3:4. Jeremiah in the name of Abba bar Mamal compares a mourner to one who ate fourth-degree food. Contrast Yose's objection to Yannai's distraction proposal.
MODEL: Distinguish the permissibility of contact, eating sancta and eating terumah, before the additional immersion for sancta.
-/
namespace Talmud.MournerContact
open Catalog

def analogy (v : Person) (touch eat : Prop) :=
  v = «rebbi-abba-b-rebbi-mamal» ∧ touch ∧ ¬ eat

def distractionAccount (v : Person) (distracted restricted : Prop) :=
  v = «rabbi-yannai» ∧ (restricted → distracted)

theorem objection (d r t : Prop) (h : distractionAccount «rabbi-yannai» d r)
    (yose : d → ¬ t) (terumah : t) : ¬ r := by
  exact fun hr => yose (h.2 hr) terumah

theorem reconcile (t : Prop) (terumah : t) :
    ∃ contact eat distracted : Prop, analogy «rebbi-abba-b-rebbi-mamal» contact eat ∧
    (distracted → ¬ t) ∧ ¬ distractionAccount «rabbi-yannai» distracted (¬ eat) := by
  refine ⟨True, False, False, ?_⟩
  simp [analogy,distractionAccount,terumah]

theorem impossible (p : Prop) : ¬ analogy «rebbi-abba-b-rebbi-mamal» p p := by
  unfold analogy
  grind

end Talmud.MournerContact
