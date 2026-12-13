import VerifiedTalmud.Catalog

/-!
# Women in Megillah 14a–15a

SOURCE: In Megillah 14b:11–13 Rav Nachman traces Huldah to Joshua.
Rabbi Yehuda traces her to Rahab in a teaching cited as an objection.
The answer combines both accounts through a marriage and distinguishes
having no sons from having no descendants.

MODELING: Parentage is an input. A common child on Huldah's ancestral
line is an explicit premise, not inferred merely from marriage. The two
child categories are those in the reply. No unnamed daughter is assigned
a historical identity. We do not establish a historical genealogy.

SOURCE: Megillah 14a:18 reads Hannah's reference to a horn through four
royal examples. We test classification of those four examples only.
Megillah 14a:13 and 15a:7 transmit two different enumerations. The second
has a variant substituting Vashti for Esther. The Hebrew witness places
Abigail and Rahab in parentheses. Goldschmidt and the English translation
include both. Comparisons of these enumerations are editorial deductions,
not judgments of anyone's qualities.
-/

namespace Talmud.Matriarchs
open Catalog

abbrev Parent := Person → Person → Prop

/-- A chain of zero or more parent-to-child steps. -/
inductive Chain (r : Parent) : Person → Person → Prop
  | same (p) : Chain r p p
  | step {p c d} : r p c → Chain r c d → Chain r p d

def ancestor (r : Parent) (p d : Person) : Prop := ∃ c, r p c ∧ Chain r c d

def sharedLine (r : Parent) (p q d : Person) : Prop :=
  ∃ c, r p c ∧ r q c ∧ Chain r c d

theorem reconciliation (r : Parent) (h : sharedLine r joshua rahab huldah) :
    ancestor r joshua huldah ∧ ancestor r rahab huldah := by
  obtain ⟨c,hj,hr,hc⟩ := h
  exact ⟨⟨c,hj,hc⟩,⟨c,hr,hc⟩⟩

theorem daughter_required (r : Parent) (daughter : Person → Prop)
    (noSons : ∀ c, r joshua c → ¬ daughter c → False) :
    sharedLine r joshua rahab huldah ↔
      ∃ c, daughter c ∧ r joshua c ∧ r rahab c ∧ Chain r c huldah := by
  constructor
  · rintro ⟨c,hj,hr,hc⟩
    exact ⟨c,Classical.byContradiction (noSons c hj),hj,hr,hc⟩
  · rintro ⟨c,_,hj,hr,hc⟩
    exact ⟨c,hj,hr,hc⟩

/-- Two reports need not establish a common first link. -/
theorem distinct_routes (x y : Person) (different : x ≠ y)
    (hx : x ≠ joshua) (_hx' : x ≠ rahab) (hy : y ≠ joshua) (_hy' : y ≠ rahab)
    (_hx : x ≠ huldah) (_hy : y ≠ huldah) :
    ∃ r : Parent, ancestor r joshua huldah ∧ ancestor r rahab huldah ∧
      ¬ sharedLine r joshua rahab huldah := by
  let r : Parent := fun p q =>
    (p = joshua ∧ q = x) ∨ (p = rahab ∧ q = y) ∨ ((p = x ∨ p = y) ∧ q = huldah)
  have e : joshua ≠ rahab := by decide
  refine ⟨r, ⟨x, by simp [r], .step (c := huldah) (by simp [r]) (.same _)⟩,
    ⟨y, by simp [r], .step (c := huldah) (by simp [r]) (.same _)⟩, ?_⟩
  rintro ⟨c,hj,hr,_⟩
  unfold r at hj hr
  grind

inductive Vessel
  | horn | flask
  deriving DecidableEq

def kings : Vessel → List Person
  | .horn => [«king-david», «king-solomon»]
  | .flask => [«king-saul», yehu]

def continued (p : Person) : Bool := p == «king-david» || p == «king-solomon»

def fits (prayer : Person) (predict : Vessel → Bool) : Prop :=
  prayer = hannah ∧ ∀ v p, p ∈ kings v → predict v = continued p

theorem unique_classifier (f : Vessel → Bool) :
    fits hannah f ↔ f = fun v => v == Vessel.horn := by
  constructor
  · intro h
    funext v
    cases v
    · exact h.2 .horn «king-david» (by simp [kings])
    · exact h.2 .flask «king-saul» (by simp [kings])
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro v p hp
    cases v <;> simp [kings] at hp <;> rcases hp with rfl | rfl <;> decide

theorem no_constant_prediction (b : Bool) : ¬ fits hannah (fun _ => b) := by
  intro h
  have e := (unique_classifier _).mp h
  have a : b = true := congrFun e .horn
  have c : b = false := congrFun e .flask
  simp_all

def seven := [sarah, miriam, deborah, hannah, abigail, huldah, esther]
def four (replace : Bool) := [sarah, abigail, rahab, if replace then vashti else esther]

def overlap (replace : Bool) := seven.filter (fun p => decide (p ∈ four replace))

theorem stable_pair (p : Person) :
    (∀ v, p ∈ overlap v) ↔ p = sarah ∨ p = abigail := by
  have h : overlap true = [sarah,abigail] := by decide
  have g : overlap false = [sarah,abigail,esther] := by decide
  simp [Bool.forall_bool, h, g]
  grind

theorem substitution (v : Bool) :
    (overlap v).length + (if v then 1 else 0) = 3 ∧
    (four v).length = 4 ∧ (esther ∈ overlap v ↔ vashti ∉ four v) := by
  cases v <;> decide

theorem always_outside (p : Person) :
    (∀ v, p ∈ seven ∧ p ∉ four v) ↔
      p = miriam ∨ p = deborah ∨ p = hannah ∨ p = huldah := by
  have h : seven.filter (fun q => decide (q ∉ four false ∧ q ∉ four true)) =
      [miriam,deborah,hannah,huldah] := by decide
  rw [← show p ∈ [miriam,deborah,hannah,huldah] ↔
      p = miriam ∨ p = deborah ∨ p = hannah ∨ p = huldah by simp]
  rw [← h]
  simp [Bool.forall_bool]
  grind

end Talmud.Matriarchs
