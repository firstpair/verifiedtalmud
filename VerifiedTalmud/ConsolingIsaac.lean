import VerifiedTalmud.Catalog
/-! Sotah 14a:4. Distinguish the deceased and the bereaved in the verse used to illustrate consolation. -/
namespace Talmud.ConsolingIsaac
open Catalog

def verse : List String := ["מות", "אברהם", "ויברך", "אלהים", "את", "יצחק", "בנו"]

def roles (deceased bereaved : Person) := deceased = «abraham» ∧ bereaved = «isaac»
theorem reading : (verse.take 2 = ["מות","אברהם"]) ∧ verse.drop 5 = ["יצחק","בנו"] ∧
    verse.length = 7 := by decide
theorem asymmetric (a b : Person) (h : roles a b) : a ≠ b ∧ ¬ roles b a := by
  obtain ⟨rfl,rfl⟩ := h
  unfold roles
  decide
theorem beneficiary (b : Person) : (∃ a, roles a b) ↔ b = «isaac» := by simp [roles]

end Talmud.ConsolingIsaac
