import VerifiedTalmud.Catalog
/-! Sanhedrin 19b:13–15. SOURCE: birth and upbringing are distinguished
in three expositions. MODEL: record the pair of roles without equating
scriptural attribution with biological descent. -/
namespace Talmud.RaisedChildren
open Catalog

def caregivers (p q : Person) := (p,q) ∈ [(«merab»,«mikhal»),(«ruth»,«naomi»),(«yokheved»,«pharaohs-daughter»)]

theorem separate (p q : Person) (h : caregivers p q) : p ≠ q := by
  simp [caregivers] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem sisters : caregivers «merab» «mikhal» ∧ «merab» ≠ «mikhal» := by
  unfold caregivers
  decide

theorem neighbors : caregivers «ruth» «naomi» ∧ ¬caregivers «naomi» «ruth» := by
  unfold caregivers
  decide

theorem palace : caregivers «yokheved» «pharaohs-daughter» ∧ ¬caregivers «pharaohs-daughter» «yokheved» := by
  unfold caregivers
  decide

theorem unique (p q r : Person) (a : caregivers p q) (b : caregivers p r) : q = r := by
  simp [caregivers] at a b
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases b with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩ <;> first | rfl | revert h; decide

end Talmud.RaisedChildren
