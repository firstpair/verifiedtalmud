import VerifiedTalmud.Catalog

namespace Talmud.HouseholdBlessing
open Catalog
set_option autoImplicit false

/-! SOURCE Berakhot 63b:23–24 with 64a:1. MODELING the eight
original sons, a mother-in-law and eight daughters-in-law. -/
def account (reporter host : Person) (original each total : Nat) :=
  reporter = «rebbi-yehudah-b-zebida» ∧ host = «obed-edom» ∧
    original = 8 ∧ each = 6 ∧ total = original + (original+1) * each

theorem inferred_rate (rate total : Nat)
    (h : total = 8 + 9 * rate) :
    account «rebbi-yehudah-b-zebida» «obed-edom» 8 rate total ↔ total = 62 := by
  simp [account]
  omega

theorem missing_mother (total : Nat)
    (h : account «rebbi-yehudah-b-zebida» «obed-edom» 8 6 total) :
    ¬∃ k : Nat, 8 + 8 * k = total := by
  simp [account] at h
  rintro ⟨k,e⟩
  omega

theorem nonuniform (n : Nat) (h : 0 < n) :
    ∃ a b, a ≠ b ∧ 8 + a + 8*b = 8 + 9*n := by
  exact ⟨n+8,n-1,by omega⟩

theorem exact_households (n : Nat) :
    8 + n*6 = 62 ↔ n = 9 := by
  omega

end Talmud.HouseholdBlessing
