import VerifiedTalmud.Catalog

namespace Talmud.MerchantLoafSources
open Catalog

/- SOURCE: Bava Metzia 56a:9–10.
MODELING: Model the Gemara's explanation of Rabbi Meir's mold rule for two differently shaped loaves. Give suppliers positive indices and assume uniform tithe status per supplier. A mismatch is possible if some assignment of statuses separates the sources. -/

def merchant (p : Person) (sources : Nat) := p=«rabbi-meir» ∧ 2≤sources ∧ sources≤3

def risk (first : Nat) (second : Nat) (sources : Nat) := 1≤first ∧ first≤sources ∧ 1≤second ∧ second≤sources ∧ ∃ paid : Nat → Prop, paid first ∧ ¬paid second

theorem differentSuppliers (first : Nat) (second : Nat) (sources : Nat) : merchant «rabbi-meir» sources → 1≤first → first≤sources → 1≤second → second≤sources → (risk first second sources ↔ first≠second) := by
  unfold merchant risk
  intro _ h1 h2 h3 h4
  constructor
  · grind
  · intro h
    exact ⟨h1,h2,h3,h4,fun i => i=first,rfl,Ne.symm h⟩

theorem singleSourceControl (first : Nat) (second : Nat) (sources : Nat) : merchant «rabbi-meir» sources → risk 1 2 sources ∧ ¬risk first second 1 := by
  unfold merchant risk
  intro h
  constructor
  · exact ⟨by decide, by grind, by decide, by grind,fun i => i=1,rfl,by decide⟩
  · grind

end Talmud.MerchantLoafSources
