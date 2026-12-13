import VerifiedTalmud.Catalog

/-!
# Scope and substitution in Jerusalem Shevuot

SOURCE: Jerusalem Talmud Shevuot 1:4:1, 1:5:1–2 (Venice).
Use this order for occasions: New Moon, pilgrimage festival, Day of
Atonement. The three cases are eating impure sacred food while pure,
lack of awareness at both endpoints, and awareness only at the end.
The Hebrew unambiguously assigns the first case to the New Moon in
the repeated statement at 1:4:1. The English repeats "holidays" there.
Keep the two reports of Rabbi Shimon separate. The second is transmitted
by Rabbi Shimon ben Yehuda. Use the conventional identification for
the unqualified tanna.

MODELING: Rank dates by the cumulative scope in the second report.
Rabbi Yose the Southerner's objection to Rabbi Yonah argues from
ascending holiness. The rival reading requires the original scope
to contain the target scope. The text contrasts the endpoints. We
test both principles over the entire three-element chain. Neither
objection is Rabbi Shimon's answer permitting substitution on the
basis of the shared subject. Guggenheimer questions the chronology
of the second explanation's attribution to Elazar in Bun's name.
Model the explanation without assigning it to an individual.

SOURCE: The annual reckoning at 1:5:2 distinguishes thirty-one
external offerings from one internal offering. The goat sent away is
mentioned separately. No hypothetical calendar is taken as historical.
-/

namespace Talmud.OfferingScope
open Catalog

abbrev Index := Fin 3

def separate (teacher : Person) (date issue : Index) :=
  teacher = «shimon-bar-yochai» ∧ issue = date

def layered (reporter teacher : Person) (date issue : Index) :=
  reporter = «rabbi-shimon-b-yehudah» ∧ teacher = «shimon-bar-yochai» ∧
    issue.val ≤ date.val

theorem strict_extension (d i : Index) :
    (layered «rabbi-shimon-b-yehudah» «shimon-bar-yochai» d i ∧
     ¬ separate «shimon-bar-yochai» d i) ↔ i.val < d.val := by
  simp [layered,separate,Fin.ext_iff]
  omega

theorem common_date (d : Index) :
    (∀ i, layered «rabbi-shimon-b-yehudah» «shimon-bar-yochai» d i ↔
      separate «shimon-bar-yochai» d i) ↔ d.val = 0 := by
  simp only [layered, separate, eq_self, true_and, Fin.ext_iff]
  constructor
  · intro h
    specialize h 0
    simp at h
    omega
  · intro h i
    omega

theorem common_case (i : Index) :
    (∀ d, layered «rabbi-shimon-b-yehudah» «shimon-bar-yochai» d i ↔
      separate «shimon-bar-yochai» d i) ↔ i.val = 2 := by
  simp [layered,separate,Fin.ext_iff]
  constructor
  · intro h
    specialize h 2
    simp at h
    omega
  · intro h d
    omega

def containsScope (reporter teacher : Person) (src dst : Index) :=
  ∀ i, layered reporter teacher dst i → layered reporter teacher src i

theorem containment_iff (s d : Index) :
    containsScope «rabbi-shimon-b-yehudah» «shimon-bar-yochai» s d ↔ d.val ≤ s.val := by
  simp [containsScope,layered]
  exact ⟨fun h => h d (Nat.le_refl _), fun h _ hi => Nat.le_trans hi h⟩

theorem coverage_chain (a b c : Index)
    (h : containsScope «rabbi-shimon-b-yehudah» «shimon-bar-yochai» a b)
    (k : containsScope «rabbi-shimon-b-yehudah» «shimon-bar-yochai» b c) :
    containsScope «rabbi-shimon-b-yehudah» «shimon-bar-yochai» a c :=
  fun i hi => h i (k i hi)

def upward (speaker hearer : Person) (src dst : Index) :=
  speaker = «rebbi-yose-the-southerner» ∧ hearer = «rabbi-yonah» ∧ src.val ≤ dst.val

theorem opposite_tests (s d : Index) :
    (upward «rebbi-yose-the-southerner» «rabbi-yonah» s d ↔
     containsScope «rabbi-shimon-b-yehudah» «shimon-bar-yochai» s d) ↔ s = d := by
  rw [containment_iff]
  simp [upward,Fin.ext_iff]
  omega

theorem missing_witness (s d : Index) :
    (upward «rebbi-yose-the-southerner» «rabbi-yonah» s d ∧ s ≠ d) ↔
     ∃ i, layered «rabbi-shimon-b-yehudah» «shimon-bar-yochai» d i ∧
       ¬ layered «rabbi-shimon-b-yehudah» «shimon-bar-yochai» s i := by
  simp [upward,layered,Fin.ext_iff]
  constructor
  · intro h
    exact ⟨d, by omega⟩
  · rintro ⟨i,h⟩
    omega

theorem no_single_source :
    ¬ ∃ s, ∀ d,
      upward «rebbi-yose-the-southerner» «rabbi-yonah» s d ∧
      containsScope «rabbi-shimon-b-yehudah» «shimon-bar-yochai» s d := by
  rintro ⟨s,h⟩
  have same (d : Index) := (opposite_tests s d).mp (iff_of_true (h d).1 (h d).2)
  have bad : (0 : Index) = 2 := (same 0).symm.trans (same 2)
  exact (by decide : (0 : Index) ≠ 2) bad

def undetected (teacher : Person) (newMoon : Prop) :=
  teacher = «rabbi-yehudah-b-ilai» ∨ (teacher = «shimon-bar-yochai» ∧ ¬ newMoon)

theorem undetected_dispute (nm : Prop) :
    (undetected «rabbi-yehudah-b-ilai» nm ∧ ¬ undetected «shimon-bar-yochai» nm) ↔ nm := by
  simp [undetected, «rabbi-yehudah-b-ilai», «shimon-bar-yochai»]

/-- Test a uniformity claim without supplying a list of cases to
Rabbi Meir. The dispute here concerns equality of scope. -/
def uniform (teacher : Person) (covers : Index → Index → Prop) :=
  teacher = «rabbi-meir» ∧ ∀ s d i, covers s i ↔ covers d i

theorem neither_uniform :
    ¬ uniform «rabbi-meir» (separate «shimon-bar-yochai») ∧
    ¬ uniform «rabbi-meir» (layered «rabbi-shimon-b-yehudah» «shimon-bar-yochai») := by
  constructor
  · intro h
    have x := (h.2 0 1 0).mp ⟨rfl,rfl⟩
    exact (by decide : (0 : Index) ≠ 1) x.2
  · intro h
    have x := (h.2 1 0 1).mp ⟨rfl,rfl,Nat.le_refl _⟩
    exact (by decide : ¬ (1:Nat) ≤ 0) x.2.2

def yearly (teacher : Person) (months outside total : Nat) :=
  teacher = «shimon-bar-yochai» ∧ outside = months + 8 + 7 + 2 + 1 + 1 ∧
  total = outside + 1

theorem annual_count (m o : Nat) :
    yearly «shimon-bar-yochai» m o 32 ↔ m = 12 ∧ o = 31 := by
  simp [yearly]
  omega

theorem extra_item (n : Nat) (h : yearly «shimon-bar-yochai» 12 31 n) :
    n + 1 = 33 ∧ ¬ yearly «shimon-bar-yochai» 12 31 (n+1) := by
  simp [yearly] at h ⊢
  omega

end Talmud.OfferingScope
