import VerifiedTalmud.Catalog

/-!
# The daughters of Zelophehad and the distribution of land

SOURCE: Venice Jerusalem Talmud Bava Batra 8:2:1–6, marked halakhah ג.
The daughters address Moses collectively. Their names come from Numbers
27:1, the opening of the episode cited at 8:2:2. We model a single
recognition decision for their petition. The premise excluding levirate
marriage follows the argument as explained by Guggenheimer. No monetary
fraction for any individual daughter is assumed.

DISPUTE: At 8:2:3 Rabbi Yoshiah starts with the Exodus generation.
Rabbi Yohanan starts with entrants and then redistributes. Rabbi Yehoshua
ben Korha counts both cohorts. Test only initial credits of an otherwise
eligible individual, not final ownership. The three and five collective
shares stated for the daughters in 8:2:1 and 8:2:3 remain separate.

MODELING: At 8:2:5–6 both parables end with equal shares for the two
branches. Compare only this endpoint. Venice has a difficult initial
letekh in the first example. We do not correct it or convert land into
produce. An equal split within each branch is an explicit extension.
A whole unit shared by branches with a and b sons is represented on a
scale of 2ab, so no fractional entitlement is rounded.
-/

namespace Talmud.JerusalemEstates
open Catalog

def daughters := [mahlah, noa, hoglah, «milcah-daughter-of-zelophehad», tirzah]

abbrev Inherits := Person → Person → Prop

def plea (father : Person) (group : List Person) (recognized levirate : Prop)
    (gets : Inherits) : Prop :=
  (recognized → ∀ p ∈ group, gets p father) ∧ (¬ recognized → levirate)

theorem joint_result (recognized levirate : Prop) (gets : Inherits)
    (h : plea zelophehad daughters recognized levirate gets) (blocked : ¬ levirate) :
    gets mahlah zelophehad ∧ gets noa zelophehad ∧ gets hoglah zelophehad ∧
    gets «milcah-daughter-of-zelophehad» zelophehad ∧ gets tirzah zelophehad := by
  have all := h.1 (Classical.byContradiction (fun hn => blocked (h.2 hn)))
  exact ⟨all _ (by decide),all _ (by decide),all _ (by decide),
    all _ (by decide),all _ (by decide)⟩

theorem denial_consequence (recognized levirate : Prop) (gets : Inherits)
    (h : plea zelophehad daughters recognized levirate gets)
    (denied : ∃ p ∈ daughters, ¬ gets p zelophehad) : levirate := by
  obtain ⟨p,hp,hn⟩ := denied
  exact h.2 (fun r => hn (h.1 r p hp))

theorem need_exclusion :
    ∃ recognized levirate : Prop, ∃ gets : Inherits,
      plea zelophehad daughters recognized levirate gets ∧ ¬ gets mahlah zelophehad := by
  exact ⟨False, True, fun _ _ => False, ⟨False.elim, fun _ => trivial⟩, id⟩

def credit (teacher : Person) (exodus plains : Bool) : Nat :=
  if teacher = «rabbi-yoshiah» then exodus.toNat
  else if teacher = «rabbi-yochanan-b-napacha» then plains.toNat
  else if teacher = «rabbi-yehoshua-b-korha» then exodus.toNat + plains.toNat
  else 0

theorem joint_credit (x m : Bool) :
    credit «rabbi-yehoshua-b-korha» x m =
      credit «rabbi-yoshiah» x m + credit «rabbi-yochanan-b-napacha» x m := by
  cases x <;> cases m <;> decide

theorem strict_gain (x m : Bool) :
    (credit «rabbi-yoshiah» x m < credit «rabbi-yehoshua-b-korha» x m ∧
     credit «rabbi-yochanan-b-napacha» x m < credit «rabbi-yehoshua-b-korha» x m) ↔
      x = true ∧ m = true := by
  cases x <;> cases m <;> decide

/-- The extra spies' share is outside both cohort indicators. -/
def threeParts (p : Person) (bonus : Nat) : Prop :=
  (p = joshua ∨ p = caleb) ∧ credit «rabbi-yehoshua-b-korha» true true + bonus = 3

theorem third_requires_extra (a b : Nat) :
    (threeParts joshua a ∧ threeParts caleb b) ↔ a = 1 ∧ b = 1 := by
  have hv : credit «rabbi-yehoshua-b-korha» true true = 2 := by decide
  simp [threeParts, hv]
  omega

theorem cohorts_insufficient (x m : Bool) :
    credit «rabbi-yehoshua-b-korha» x m < 3 := by
  cases x <;> cases m <;> decide

def branchShares (a b : Nat) : Nat × Nat := (a * b, b * a)

theorem equal_branches (a b : Nat) :
    (branchShares a b).1 = (branchShares a b).2 ∧
    (branchShares a b).1 + (branchShares a b).2 = 2 * (a*b) := by
  simp [branchShares, Nat.mul_comm b a, Nat.two_mul]

def nineOne (author : Person) (single eachOfNine : Nat) : Prop :=
  (author = rabi ∧ single = 9 * eachOfNine) ∨
    (author = «rabbi-dostai-b-yehuda» ∧ 2 * single = single + 9 * eachOfNine)

theorem parables_agree (single eachOfNine : Nat) :
    nineOne rabi single eachOfNine ↔ nineOne «rabbi-dostai-b-yehuda» single eachOfNine := by
  simp [nineOne, rabi, «rabbi-dostai-b-yehuda»]
  omega

theorem unique_split (single eachOfNine : Nat)
    (h : nineOne «rabbi-dostai-b-yehuda» single eachOfNine)
    (total : single + 9 * eachOfNine = 180) :
    single = 90 ∧ eachOfNine = 10 := by
  simp [nineOne, rabi, «rabbi-dostai-b-yehuda»] at h
  omega

theorem equal_per_person_impossible (eachShare : Nat) (positive : 0 < eachShare) :
    ¬ nineOne rabi eachShare eachShare := by
  intro h
  simp [nineOne, rabi, «rabbi-dostai-b-yehuda»] at h
  omega

end Talmud.JerusalemEstates
