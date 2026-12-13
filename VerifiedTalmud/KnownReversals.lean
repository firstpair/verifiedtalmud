import VerifiedTalmud.Catalog

namespace Talmud.KnownReversals
open Catalog

/- SOURCE: Kiddushin 71a:7–8.
MODELING: Abaye reads the two cases as publicly known interventions. Model only whether a public classification changes. No disclosure of a private assessment, identification of an actual family, or endorsement of a classification. -/

def intervention (p : Person) (earlier current : Bool) :=
  p = «ben-tziyyon» ∧ current ≠ earlier
def correction (via agent : Person) (known : Prop) (original current result : Bool) :=
  via = «abaye» ∧ agent = «elijah» ∧
  ((known ∧ result = original) ∨ (¬ known ∧ result = current))

theorem detectable {earlier now after} {known : Prop}
    (i : intervention «ben-tziyyon» earlier now)
    (c : correction «abaye» «elijah» known earlier now after) :
    after ≠ now ↔ known := by
  rcases c.2.2 with ⟨h,e⟩ | ⟨h,e⟩
  · simp [e,h,Ne.symm i.2]
  · simp [e,h]

theorem stable {a b c d} {known : Prop}
    (first : correction «abaye» «elijah» known a b c)
    (second : correction «abaye» «elijah» known a c d) : d = c := by
  rcases first.2.2 with ⟨h,e⟩ | ⟨h,e⟩ <;>
    rcases second.2.2 with ⟨k,f⟩ | ⟨k,f⟩ <;> simp_all

theorem hidden (now : Bool) :
    ∃ a b, a ≠ b ∧ correction «abaye» «elijah» False a now now ∧
      correction «abaye» «elijah» False b now now := by
  exact ⟨false,true,by decide,⟨rfl,rfl,Or.inr ⟨id,rfl⟩⟩,⟨rfl,rfl,Or.inr ⟨id,rfl⟩⟩⟩

theorem bothDirections (b : Bool) :
    intervention «ben-tziyyon» b (!b) ∧ correction «abaye» «elijah» True b (!b) b := by
  cases b <;> simp [intervention,correction]

end Talmud.KnownReversals
