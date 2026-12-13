import VerifiedTalmud.Catalog
/-! 11b:5–6. Distinguish two readings of the brief comment on the season. One leaves the ordinary two-factor requirement intact and changes only the occasion for rejoicing. The other permits intercalation on the seasonal factor alone. The text leaves the choice open. -/
namespace Talmud.SeasonalAmbiguity
open Catalog

def ordinary (grain fruit season : Prop) :=
  (grain ∧ fruit) ∨ (grain ∧ season) ∨ (fruit ∧ season)

def permits (who : Person) (seasonAlone : Bool) (g f s : Prop) :=
  who = «rabban-shimon-b-gamliel-(ii)» ∧ (ordinary g f s ∨ (seasonAlone = true ∧ s))

theorem separates (g f s : Prop) :
    permits «rabban-shimon-b-gamliel-(ii)» true g f s ∧ ¬ permits «rabban-shimon-b-gamliel-(ii)» false g f s ↔ s ∧ ¬g ∧ ¬f := by
  simp [permits,ordinary]
  grind

theorem both (g f s : Prop) :
    (∀ a, permits «rabban-shimon-b-gamliel-(ii)» a g f s) ↔ ordinary g f s := by
  constructor
  · intro h
    simpa [permits] using h false
  · exact fun h _ => ⟨rfl,Or.inl h⟩

theorem noSeason (a : Bool) (g f : Prop) :
    permits «rabban-shimon-b-gamliel-(ii)» a g f False ↔ g ∧ f := by
  simp [permits,ordinary]

end Talmud.SeasonalAmbiguity
