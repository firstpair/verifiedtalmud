import VerifiedTalmud.Catalog

namespace Talmud.BasinNight
open Catalog

/- SOURCE: Jerusalem Yoma 2:1:13.
MODELING: Use loss of validity for hands and for the basin as
two independent propositions. Preserve the initial analogy, the
objection and the final qualification. Do not transfer the disputed
scope of the last words to an entire night and day. -/

def analogy (speaker : Person) (hands basin : Prop) :=
  speaker = «rebbi-hilfai» ∧ (¬ hands → ¬ basin)

def challenge (teacher : Person) (hands basin : Prop) :=
  teacher = «rabbi-elazar-b-shimon» ∧ ¬ hands ∧ basin

theorem preciseFailure (h b : Prop) :
    ¬ analogy «rebbi-hilfai» h b ↔ challenge «rabbi-elazar-b-shimon» h b := by
  unfold analogy challenge
  grind

theorem sameScope :
    ¬ ∃ h b, analogy «rebbi-hilfai» h b ∧ challenge «rabbi-elazar-b-shimon» h b := by
  rintro ⟨h,b,k,e⟩
  exact (preciseFailure h b).mpr e k

theorem limitScope {I : Type} (hands basin scope : I → Prop) :
    (∀ i, scope i → analogy «rebbi-hilfai» (hands i) (basin i)) ↔
    (∀ i, challenge «rabbi-elazar-b-shimon» (hands i) (basin i) → ¬ scope i) := by
  simp only [← preciseFailure]
  grind

theorem distinctTransitions {I : Type} (a b : I) :
    (∃ h k : I → Prop, analogy «rebbi-hilfai» (h a) (k a) ∧
      challenge «rabbi-elazar-b-shimon» (h b) (k b)) ↔ a ≠ b := by
  constructor
  · rintro ⟨h,k,u,v⟩ rfl
    exact (preciseFailure _ _).mpr v u
  · intro e
    exact ⟨fun _ => False,fun x => x = b,⟨rfl,fun _ => e⟩,⟨rfl,id,rfl⟩⟩

end Talmud.BasinNight
