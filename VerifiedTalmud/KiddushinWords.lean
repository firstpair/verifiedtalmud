import VerifiedTalmud.Catalog

/-!
# Comparative words and explicit descriptions

SOURCE: Jerusalem Talmud Kiddushin 3:9:1–2 (Venice). Rabbi Meir and
Rabbi Yose read "older" and "younger" differently in two groups.
Rav Hama specifies two from each. Rabbi Yaakov bar Aha gives his
own household as an example. Neither statement assigns him a ruling.

MODELING: Take four distinct ages in decreasing order, with both
members of the older pair older than both members of the younger.
Rank zero is the oldest. A candidate is someone the wording leaves
restricted in the Mishnah. Do not decide who was actually betrothed.
Compare the single-group rule only in a controlled four-person example.

SOURCE: Jerusalem Talmud Kiddushin 2:2:1,3–4. Rabbi Yohanan reports
that Rabbi Shimon's favorable-misstatement rule does not extend to
lineage. Abba bar Mamal reads a promise of service as availability
to the recipient, not mere existence.

MODELING: Examine mismatches only. Use favorable financial substitution
and a supposed improvement in lineage as two separate categories.
-/

namespace Talmud.KiddushinWords
open Catalog

inductive Word where
  | older | younger
  deriving DecidableEq

def rank (w : Word) (i : Fin 4) :=
  match w with
  | .older => i.val
  | .younger => 3 - i.val

def candidate (teacher : Person) (w : Word) (i : Fin 4) : Prop :=
  (teacher = «rabbi-meir» ∧ rank w i < 3) ∨
  (teacher = «rabbi-yose-b-chalafta» ∧ rank w i = 0)

theorem middle_only (w : Word) (i : Fin 4) :
    (candidate «rabbi-meir» w i ∧ ¬ candidate «rabbi-yose-b-chalafta» w i) ↔
      i.val = 1 ∨ i.val = 2 := by
  cases w <;> simp [candidate,rank,«rabbi-meir»,«rabbi-yose-b-chalafta»] <;> omega

theorem both_words (i : Fin 4) :
    (candidate «rabbi-meir» .older i ∧ candidate «rabbi-meir» .younger i) ↔
      ¬ (∃ w, candidate «rabbi-yose-b-chalafta» w i) := by
  simp [candidate,«rabbi-meir»,«rabbi-yose-b-chalafta»]
  constructor
  · rintro h w
    cases w <;> simp [rank] at * <;> omega
  · intro h
    have ho := h .older
    have hy := h .younger
    simp [rank] at *
    omega

theorem identifies_word (i : Fin 4) :
    (∃ w, candidate «rabbi-yose-b-chalafta» w i) ↔
    ¬ (candidate «rabbi-meir» .older i ↔ candidate «rabbi-meir» .younger i) := by
  have h := both_words i
  simp [candidate,rank,«rabbi-meir»,«rabbi-yose-b-chalafta»] at h ⊢
  grind

theorem age_reversal (p : Person) (i : Fin 4) :
    candidate p .older i ↔ candidate p .younger ⟨3 - i.val, by omega⟩ := by
  have h : 3 - (3 - i.val) = i.val := by omega
  simp [candidate,rank,h]

def twoPairs (source exemplar : Person) (a b : Nat) :=
  source = «rav-hama» ∧ exemplar = «rabbi-yaakov-b-acha» ∧ a = 2 ∧ b = 2

theorem border_pair (a b : Nat) (h : twoPairs «rav-hama» «rabbi-yaakov-b-acha» a b)
    (i : Fin 4) (w : Word) :
    (candidate «rabbi-meir» w i ∧ ¬ candidate «rabbi-yose-b-chalafta» w i) ↔
      i.val + 1 = a ∨ i.val = a := by
  rw [middle_only]
  unfold twoPairs at h
  omega

theorem group_matters (w : Word) (i : Fin 4) :
    (¬ (candidate «rabbi-meir» w i ↔ rank w i = 0)) ↔
      i.val = 1 ∨ i.val = 2 := by
  cases w <;> simp [candidate,rank,«rabbi-meir»,«rabbi-yose-b-chalafta»] <;> omega

def exceptionApplies (reporter teacher : Person) (better lineage : Prop) :=
  reporter = «rabbi-yochanan-b-napacha» ∧ teacher = «shimon-bar-yochai» ∧
    better ∧ ¬ lineage

theorem misleading_upgrade (better lineage : Prop) :
    (better ∧ ¬ exceptionApplies «rabbi-yochanan-b-napacha» «shimon-bar-yochai» better lineage)
      ↔ better ∧ lineage := by
  simp [exceptionApplies]
  grind

theorem no_benefit_only_test :
    ¬ ∃ test : Prop → Prop, ∀ b l,
      (test b ↔ exceptionApplies «rabbi-yochanan-b-napacha» «shimon-bar-yochai» b l) := by
  rintro ⟨test,h⟩
  have hx := (h True False).mpr ⟨rfl,rfl,trivial,id⟩
  exact ((h True True).mp hx).2.2.2 trivial

def service (teacher : Person) (present available : Prop) :=
  teacher = «rebbi-abba-b-rebbi-mamal» ∧ present ∧ available

theorem remote_service (p a : Prop) :
    (¬ (p ↔ service «rebbi-abba-b-rebbi-mamal» p a)) ↔ p ∧ ¬ a := by
  simp [service]

end Talmud.KiddushinWords
