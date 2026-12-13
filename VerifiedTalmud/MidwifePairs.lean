import VerifiedTalmud.Catalog
/-! Sotah 11b:11–13. DISPUTE: daughter or daughter-in-law.
The text leaves the two amoraic assignments unordered. MODEL: pair
membership and the identification in the following supporting teaching. -/
namespace Talmud.MidwifePairs
open Catalog

inductive Link where | daughter | inLaw deriving DecidableEq
open Link
def memberOf (k : Link) (p : Person) :=
  p = «yokheved» ∨ p = (if k = daughter then «miriam» else «elisheva»)

theorem shared (p : Person) : (∀ k, memberOf k p) ↔ p = «yokheved» := by
  constructor
  · intro h
    by_cases a : p = «yokheved»
    · exact a
    · have b : p = «miriam» := (h daughter).resolve_left a
      have c : p = «elisheva» := (h inLaw).resolve_left a
      exact False.elim ((by decide : «miriam» ≠ «elisheva») (b.symm.trans c))
  · rintro rfl k
    exact .inl rfl

theorem identifies (k : Link) : memberOf k «miriam» ↔ k = daughter := by
  cases k <;> unfold memberOf <;> decide

theorem alternative (k : Link) : memberOf k «elisheva» ↔ k = inLaw := by
  cases k <;> unfold memberOf <;> decide

theorem incompatible (k : Link) : ¬(memberOf k «miriam» ∧ memberOf k «elisheva») := by
  rw [identifies,alternative]
  cases k <;> simp

theorem support (k : Link) (h : memberOf k «miriam») : memberOf k «yokheved» ∧ ¬memberOf k «elisheva» :=
  ⟨(shared _).mpr rfl k,fun a => incompatible _ ⟨h,a⟩⟩

end Talmud.MidwifePairs
