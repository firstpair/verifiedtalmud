import VerifiedTalmud.Catalog

namespace Talmud.SeasonalInquiry
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 9:6:3.
MODELING: Test Johanan’s consultation-season reading only near the rains. Compare with a hypothetical rule keyed to the incident season. -/

def query (p : Person) (rainyQuery : Prop) (rainyAnswer : Prop) (near : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (near → (rainyAnswer ↔ rainyQuery))

def incident (rainyEvent : Prop) (rainyAnswer : Prop) := rainyAnswer ↔ rainyEvent

theorem seasonChange (rainyEvent : Prop) (rainyQuery : Prop) (rainyAnswer : Prop) (near : Prop) : near → (¬(query «rabbi-yochanan-b-napacha» rainyQuery rainyAnswer near ↔ incident rainyEvent rainyAnswer) ↔ ¬(rainyEvent ↔ rainyQuery)) := by
  unfold query incident at *
  grind

theorem requiredDistance (rainyEvent : Prop) (rainyQuery : Prop) (rainyAnswer : Prop) (near : Prop) : query «rabbi-yochanan-b-napacha» rainyQuery rainyAnswer near → incident rainyEvent rainyAnswer → ¬(rainyQuery ↔ rainyEvent) → ¬near := by
  unfold query incident at *
  grind

end Talmud.SeasonalInquiry
