import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 3b:16–17 and 4a:1–7.
MODEL: One kortov is added to 191 or 192 kortov of drawn water.
Separate the readings of the first clause from the rulings on the
two mixtures. Only the disqualifying effect in the stated cases is tested.
-/

namespace Talmud.ImmersionColors
open Catalog

inductive Mixture where | wineShort | wineFull | milkShort
  deriving DecidableEq

def initial : Mixture → Nat
  | .wineFull => 192
  | _ => 191

/-- The addition is one kortov in each case. -/
abbrev appearance (teacher : Person) (m : Mixture) : Prop :=
  teacher = «rabbi-yohanan-b-nuri» ∧ initial m + 1 ≥ 192 ∧ m = .milkShort

/-- The full-water wine case is decisive for the first tanna only
    when the first clause is taught with the shortfall. -/
abbrev firstTanna (mentionsShort : Bool) (m : Mixture) : Prop :=
  mentionsShort = true ∧ initial m ≥ 192

theorem equalVolume :
    initial .wineShort + 1 = initial .milkShort + 1 ∧
    ¬ appearance «rabbi-yohanan-b-nuri» .wineShort ∧
    appearance «rabbi-yohanan-b-nuri» .milkShort := by
  unfold initial
  decide

theorem noVolumeRule (f : Nat → Prop) :
    ¬ (∀ m, f (initial m + 1) ↔ appearance «rabbi-yohanan-b-nuri» m) := by
  intro h
  have e := equalVolume
  have g := (h .milkShort).mpr e.2.2
  rw [← e.1] at g
  exact e.2.1 ((h .wineShort).mp g)

theorem quantityOnly (short : Bool) (m : Mixture) :
    (firstTanna short m ∧ ¬ appearance «rabbi-yohanan-b-nuri» m) ↔
    short = true ∧ m = .wineFull := by
  cases short <;> cases m <;> decide

theorem appearanceOnly (short : Bool) (m : Mixture) :
    (appearance «rabbi-yohanan-b-nuri» m ∧ ¬ firstTanna short m) ↔
    m = .milkShort := by
  cases short <;> cases m <;> decide

/-- Reported results for the full-water wine case. -/
abbrev report (speaker : Person) (invalid : Bool) : Prop :=
  (speaker = «rav» ∧ invalid = false) ∨
  (speaker = «rabbi-chiyya» ∧ invalid = true)

theorem conflictingReports (r c : Bool) (hr : report «rav» r)
    (hc : report «rabbi-chiyya» c) :
    r ≠ c ∧ (r = true ↔ appearance «rabbi-yohanan-b-nuri» .wineFull) ∧
    (c = true ↔ firstTanna true .wineFull) := by
  revert hr hc
  cases r <;> cases c <;> decide

abbrev reading (speaker : Person) (short : Bool) : Prop :=
  speaker = «rav-pappa» ∨ (speaker = «rava» ∧ short = true) ∨
  (speaker = «rav-yosef-b-chiyya» ∧ short = false)

theorem separatingCase (m : Mixture) :
    (∃ a b, reading «rav-pappa» a ∧ reading «rav-pappa» b ∧
     firstTanna a m ∧ ¬ firstTanna b m) ↔ m = .wineFull := by
  cases m <;> decide

theorem alternative (s : Bool) (h : reading «rav-yosef-b-chiyya» s)
    (m : Mixture) :
    (firstTanna s m ↔ appearance «rabbi-yohanan-b-nuri» m) ↔ m ≠ .milkShort := by
  revert h
  cases s <;> cases m <;> decide

theorem distinctRecensions (a b : Bool) (ha : reading «rava» a)
    (hb : reading «rav-yosef-b-chiyya» b) :
    a ≠ b ∧ firstTanna a .wineFull ∧ ¬ firstTanna b .wineFull ∧
    ∀ m, m ≠ .wineFull → (firstTanna a m ↔ firstTanna b m) := by
  have x : a = true := by revert ha; cases a <;> decide
  have y : b = false := by revert hb; cases b <;> decide
  subst a b
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro m
  cases m <;> decide

end Talmud.ImmersionColors
