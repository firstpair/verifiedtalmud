import VerifiedTalmud.Catalog

/-!
Sukkah 56a:3–12, Jerusalem Sukkah 5:8:3.
DISPUTE: the festival-specific blessing or the more frequent one.
A causal reason at kiddush need not apply to independent blessings.
MODELING: separate the school positions from those of the individuals.
-/
namespace Talmud.FestivalOrder
open Catalog

inductive Reason | occasion | frequency deriving DecidableEq
open Reason

def basis (p : Person) (r : Reason) :=
  (p = rav ∧ r = occasion) ∨ (p = «rabbah-bar-bar-chanah» ∧ r = frequency)

def chosen (r : Reason) (specific usual : Bool) :=
  match r with
  | occasion => specific
  | frequency => usual

def putsFirst (p : Person) (specific usual : Bool) :=
  ∃ r, basis p r ∧ chosen r specific usual = true

theorem disagreement (s f : Bool) :
    (putsFirst rav s f ↔ putsFirst «rabbah-bar-bar-chanah» s f) ↔ s = f := by
  have ne : rav ≠ «rabbah-bar-bar-chanah» := by decide
  cases s <;> cases f <;> simp [putsFirst,basis,ne,ne.symm,chosen]

inductive School | shammaiHouse | hillelHouse deriving DecidableEq
open School
def schoolRule (h : School) (dayBringsWine wineEnablesKiddush dayFirst : Prop) :=
  match h with
  | shammaiHouse => dayBringsWine → dayFirst
  | hillelHouse => wineEnablesKiddush → ¬dayFirst

theorem rav_compatible (prerequisite : Prop) :
    schoolRule hillelHouse False prerequisite (putsFirst rav true false) ↔ ¬prerequisite := by
  have r : putsFirst rav true false := ⟨occasion,.inl ⟨rfl,rfl⟩,rfl⟩
  simp [schoolRule,r]

theorem rabba_compatible (prerequisite : Prop) :
    schoolRule shammaiHouse prerequisite False
      (putsFirst «rabbah-bar-bar-chanah» true false) ↔ ¬prerequisite := by
  have ne : «rabbah-bar-bar-chanah» ≠ rav := by decide
  simp [schoolRule,putsFirst,basis,ne,chosen]

theorem no_forced_alignment (p : Person) (h : School) :
    ∃ order : Bool → Prop, schoolRule h True True (order true) ∧
      (order false ↔ putsFirst p true false) := by
  cases h
  · exact ⟨fun b => if b then True else putsFirst p true false,fun _ => trivial,Iff.rfl⟩
  · exact ⟨fun b => if b then False else putsFirst p true false,fun _ => id,Iff.rfl⟩

/-- Code each result by whether the sukka blessing comes first. -/
def ruling (p : Person) (sukkaFirst : Bool) :=
  (p = «rav-nahman-b-hisda» ∧ sukkaFirst = false) ∨
  (p = «rav-sheshet-b-rav-idi» ∧ sukkaFirst = true)

theorem final_pair (p : Person) (b : Bool) (h : ruling p b) :
    ((b = true ↔ putsFirst rav true false) ↔ p = «rav-sheshet-b-rav-idi») ∧
    ((b = true ↔ putsFirst «rabbah-bar-bar-chanah» true false) ↔ p = «rav-nahman-b-hisda») := by
  have ne : rav ≠ «rabbah-bar-bar-chanah» := by decide
  have ne' : «rav-nahman-b-hisda» ≠ «rav-sheshet-b-rav-idi» := by decide
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
    simp [putsFirst,basis,chosen,ne,ne.symm,ne',ne'.symm]

def leavenFirst (view : Option Person) := view = some «abba-shaul»

theorem which_bread (view : Option Person) :
    (leavenFirst view ↔ putsFirst rav true false) ↔ view = some «abba-shaul» := by
  have r : putsFirst rav true false := ⟨occasion,.inl ⟨rfl,rfl⟩,rfl⟩
  simp [r,leavenFirst]

/-- For the Jerusalem report, true means leavened bread first and
the two reasons are affection for matza versus frequency of leaven. -/
def supports (affection : Bool) (leavened : Bool) := leavened = !affection

theorem different_reasons (byAffection : Bool) :
    (supports byAffection true ↔ leavenFirst (some «abba-shaul»)) ↔ byAffection = false := by
  cases byAffection <;> unfold supports leavenFirst <;> decide

theorem pattern_not_reason :
    leavenFirst (some «abba-shaul») ∧ supports false true ∧
    chosen occasion true false ≠ chosen frequency true false ∧
    chosen occasion true true = chosen frequency true true := by
  unfold leavenFirst supports
  decide

end Talmud.FestivalOrder
