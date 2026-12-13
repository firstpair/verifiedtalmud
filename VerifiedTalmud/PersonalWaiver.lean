import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 3b:7–10 and Bava Metzia 51b:1–7.
MODEL: Assume an otherwise available monetary benefit. Distinguish the
person's waiver from an attempt to suspend the law itself. In the sale
case isolate Rava's resolution of the objection without assigning it to
Abaye. This reconstruction concerns the wording in the passages.
-/

namespace Talmud.PersonalWaiver
open Catalog

inductive Form where | personal | law
  deriving DecidableEq

/-- Benefit after the stipulated clause, given the default eligibility. -/
abbrev keeps (authority : Person) (form : Form) (eligible : Bool) : Prop :=
  authority = «shmuel-(amora)» ∧ eligible = true ∧ form = .law

/-- Rav Anan reports the distinction for sales in Shmuel's name. -/
abbrev sale (reporter authority : Person) (form : Form) (eligible : Bool) : Prop :=
  reporter = «rav-anan» ∧ authority = «shmuel-(amora)» ∧
    eligible = true ∧ form ≠ .personal

theorem sameDistinction (f : Form) (e : Bool) :
    sale «rav-anan» «shmuel-(amora)» f e ↔ keeps «shmuel-(amora)» f e := by
  cases f <;> cases e <;> decide

theorem apparentConflict (loan goods : Form) :
    (keeps «shmuel-(amora)» loan true ∧ ¬ sale «rav-anan» «shmuel-(amora)» goods true) ↔
      loan = .law ∧ goods = .personal := by
  cases loan <;> cases goods <;> decide

theorem identifyForm (f g : Form) (e : Bool) :
    ((sale «rav-anan» «shmuel-(amora)» f e ↔ keeps «shmuel-(amora)» g e) ↔
      f = g ∨ e = false) := by
  cases f <;> cases g <;> cases e <;> decide

/-- The sale dispute under Rava's distinction. Only personal wording. -/
abbrev claim (interpreter sage : Person) (known eligible : Bool) : Prop :=
  interpreter = «rava» ∧ eligible = true ∧ ¬ ((sage = «rav» ∧ known = true) ∨ sage = «shmuel-(amora)»)

/-- Restrict the comparison to the two authorities named in Makkot. -/
theorem divergence (d e : Bool) :
    (claim «rava» «rav» d e ∧ ¬ claim «rava» «shmuel-(amora)» d e) ↔
    d = false ∧ e = true := by
  cases d <;> cases e <;> decide

theorem fullDisclosure (d : Bool) :
    (∀ e, claim «rava» «rav» d e ↔ claim «rava» «shmuel-(amora)» d e) ↔
    d = true := by
  cases d <;> decide

/-- Exact disclosure of the value in either orientation of the example. -/
def explicitSale (reader : Person) (price value stated : Nat) : Prop :=
  reader = «rava» ∧ price ≠ value ∧ stated = value

theorem reversedSale (p v : Nat) (h : p ≠ v) :
    explicitSale «rava» p v v ∧ explicitSale «rava» v p p ∧
    ¬ explicitSale «rava» v p v := by
  simp [explicitSale, h, Ne.symm h]

theorem reversedExample :
    explicitSale «rava» 200 100 100 ∧ explicitSale «rava» 100 200 200 ∧
    ¬ ∃ stated, explicitSale «rava» 200 100 stated ∧
      explicitSale «rava» 100 200 stated := by
  simp [explicitSale]

/-- Omission is distinct from a truthful, express statement of value. -/
abbrev disclosed (reader : Person) (price value : Nat) (notice : Option Nat) : Prop :=
  ∃ stated, notice = some stated ∧ explicitSale reader price value stated

theorem noPriceRule (p v : Nat) (h : p ≠ v) (f : Nat → Nat → Prop) :
    ¬ (∀ notice, (notice = none ∨ notice = some v) → (f p v ↔
      ∃ known, (known = true ↔ disclosed «rava» p v notice) ∧
               claim «rava» «rav» known true)) := by
  intro rule
  have first := (rule none (Or.inl rfl)).mpr ⟨false, by simp [disclosed], by decide⟩
  obtain ⟨known,hk,keep⟩ := (rule (some v) (Or.inr rfl)).mp first
  have hy := hk.mpr ⟨v,rfl,rfl,h,rfl⟩
  exact keep.2.2 (Or.inl ⟨rfl,hy⟩)

end Talmud.PersonalWaiver
