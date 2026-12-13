import VerifiedTalmud.Catalog
import VerifiedTalmud.InheritedAssets
/-! 8:6:1–2. SOURCE compare the named objection in both corpora. MODELING apply the Jerusalem discussion’s upkeep qualification to the majority. -/
namespace Talmud.HouseholdUpkeep
open Catalog

def closing : List String := ["לֹא", "תִמְכּוֹר", "מִפְּנֵי", "שֶׁהֵן", "שׁבָח", "בֵּית", "אָבִיהָ."]

open InheritedAssets

def preserves (v : Option Person) (income cost : Nat) :=
  cost ≤ income ∨ ∃ t, v = some t ∧ recorded t .household

theorem contrast (i c : Nat) :
    preserves (some «rabban-shimon-b-gamliel-(ii)») i c ∧ ¬ preserves none i c ↔ i < c := by
  simp [preserves,recorded]

theorem breakEven (cost : Nat) (v : Option Person) : preserves v cost cost :=
  Or.inl (Nat.le_refl _)

theorem commonAttribution : recorded «rabban-shimon-b-gamliel-(ii)» .household ∧ closing.length = 7 := by
  exact ⟨.inl ⟨rfl,rfl⟩,by decide⟩

end Talmud.HouseholdUpkeep
