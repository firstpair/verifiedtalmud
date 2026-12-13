import VerifiedTalmud.Catalog

/-!
# Bava Batra 116b–120a

MODELING: count the heads of entitlement used in the discussion,
not equal acreage. The daughters inherit collectively. These counts
do not specify an individual daughter's share of the field.
-/

namespace Talmud.Allotments
open Catalog
set_option autoImplicit false

/-! ## Bava Batra 116b:4, 117a:2–4, 118a:2–3 and 118b:8–12 -/

/-- DISPUTE: Rabbi Yoshiya starts with those who left Egypt.
Rabbi Yonatan starts with entrants and returns portions through
the older generation. Exclude the third account in 117a:5. -/
inductive Basis
  | exodus | entry

def teacher : Basis → Person
  | .exodus => «rabbi-yoshiah»
  | .entry => «rabbi-yonatan»

/-- SOURCE: Zelophehad has a direct portion on the Exodus reading
only. Both calculations include the ordinary and firstborn shares
through Hepher. Each proposed paternal uncle adds one count. -/
def shares (father : Person) (b : Basis) (uncles : Nat) : Nat :=
  if father = «zelophehad» then
    (match b with | .exodus => 1 | .entry => 0) + 2 + uncles
  else 0

theorem missing_exodus (b : Basis) (h : teacher b = «rabbi-yoshiah») (n : Nat) :
    6 + shares «zelophehad» b n = 10 ↔ n = 1 := by
  cases b
  · simp [shares]
    omega
  · exact False.elim ((by unfold teacher; decide : teacher .entry ≠ «rabbi-yoshiah») h)

theorem missing_entry (b : Basis) (h : teacher b = «rabbi-yonatan») (n : Nat) :
    6 + shares «zelophehad» b n = 10 ↔ n = 2 := by
  cases b
  · exact False.elim ((by unfold teacher; decide : teacher .exodus ≠ «rabbi-yonatan») h)
  · simp [shares]
    omega

theorem equal_counts (x y : Nat) :
    shares «zelophehad» .exodus x = shares «zelophehad» .entry y ↔
    y = x + 1 := by
  simp [shares]
  omega

/-- SOURCE: Rabbi Yehuda counts four in 119a:5. The count alone
cannot identify which initial allocation rule was used. -/
def matchesFour (p father : Person) (b : Basis) : Prop :=
  p = «rabbi-yehudah-b-ilai» ∧ ∃ n, shares father b n = 4

theorem four_underdetermines (b : Basis) :
    matchesFour «rabbi-yehudah-b-ilai» «zelophehad» b := by
  refine ⟨rfl, ?_⟩
  cases b
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- MODELING: generalize Rabbi Yehuda HaNasi's illustration of
Rabbi Yonatan's account to two branches with arbitrary numbers of
contributors. Initial and final branch amounts use half portions. -/
def redistributed (p : Person) (a b left right : Nat) : Prop :=
  p = «rabi» ∧ left + right = 2 * a + 2 * b ∧ left = right

theorem equal_branches (a b left right : Nat) :
    redistributed «rabi» a b left right ↔ left = a + b ∧ right = a + b := by
  simp [redistributed]
  omega

theorem smaller_branch_gains (a b left right : Nat)
    (h : redistributed «rabi» a b left right) :
    (2 * a < left ∧ right < 2 * b) ↔ a < b := by
  rw [equal_branches] at h
  omega

/-! ## Moses' question, Bava Batra 119a:6 and 119b:2–4 -/

/-- SOURCE: Rabbi Shimon HaShikmoni distinguishes knowing the
daughters inherit from knowing whether they get the firstborn bonus.
MODELING: the two base entitlements in the Exodus account are fixed.
Vary only the legal possession of Hepher's land, before considering
any collateral inheritances. Physical entry is a separate question. -/
def possibleCount (reporter judge father : Person) (possessed : Bool) (n : Nat) : Prop :=
  reporter = «rabbi-shimon-hashiqmoni» ∧ judge = «moses» ∧ father = «zelophehad» ∧
  n = 2 + (if possessed then 1 else 0)

theorem inheritance_before_bonus (n : Nat) :
    (∃ held, possibleCount «rabbi-shimon-hashiqmoni» «moses» «zelophehad» held n) ↔
    n = 2 ∨ n = 3 := by
  constructor
  · rintro ⟨held, h⟩
    cases held <;> simp [possibleCount] at h <;> omega
  · rintro (rfl | rfl)
    · exact ⟨false, by simp [possibleCount]⟩
    · exact ⟨true, by simp [possibleCount]⟩

/-! ## Two orders in Bava Batra 120a:4–5 -/

/-- SOURCE: Numbers 36:11 and 27:1 in the orders cited on 120a.
The school of Rabbi Yishmael gives a distinct interpretation of
their equal stature. No numerical ranking of merit is assumed.
The catalog's bare milcah denotes Nahor's wife, a different person. -/
theorem same_daughters (daughter : Person) :
    daughter ∈ [«mahlah», «tirzah», «hoglah», Catalog.«milcah-daughter-of-zelophehad», «noa»] ↔
    daughter ∈ [«mahlah», «noa», «hoglah», Catalog.«milcah-daughter-of-zelophehad», «tirzah»] := by
  simp only [List.mem_cons, List.not_mem_nil]
  grind

theorem changed_places (index : Nat) :
    ([«mahlah», «tirzah», «hoglah», Catalog.«milcah-daughter-of-zelophehad», «noa»][index]? ≠
     [«mahlah», «noa», «hoglah», Catalog.«milcah-daughter-of-zelophehad», «tirzah»][index]?) ↔
     index = 1 ∨ index = 4 := by
  match index with
  | 0 | 1 | 2 | 3 | 4 | _+5 =>
    simp [show «tirzah» ≠ «noa» by decide, show «noa» ≠ «tirzah» by decide]

end Talmud.Allotments
