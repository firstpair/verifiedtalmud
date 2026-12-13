import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 9a:3–4,9, 9b:1–3 and 10a:1–3.
MODEL: A suffix is a residue from 0 through 99. The Sabbatical reckoning
uses full years since the destruction, with zero marking a cycle boundary.
The promissory note is a separate example about competing origins for a date.
-/

namespace Talmud.EraYears
open Catalog

inductive Era where
  | destruction | messianic
  deriving DecidableEq

def suffix (sage : Person) (era : Era) (scribe taught : Nat) : Prop :=
  sage = «rav-pappa» ∧ taught =
    (scribe + (match era with | .destruction => 20 | .messianic => 48)) % 100

theorem destructionOffset (elapsed : Nat) :
    suffix «rav-pappa» .destruction (elapsed + 380) (elapsed % 100) := by
  simp only [suffix, true_and]
  omega

theorem recoverScribe (year taught : Nat)
    (h : suffix «rav-pappa» .destruction year taught) :
    (taught + 80) % 100 = year % 100 := by
  simp only [suffix] at h
  omega

theorem recoverOther (year taught : Nat)
    (h : suffix «rav-pappa» .messianic year taught) :
    (taught + 52) % 100 = year % 100 := by
  simp only [suffix] at h
  omega

theorem compareReadings (s d m : Nat)
    (hd : suffix «rav-pappa» .destruction s d)
    (hm : suffix «rav-pappa» .messianic s m) :
    m = (d + 28) % 100 ∧ m ≠ d := by
  simp only [suffix] at hd hm
  omega

def cycle (sage : Person) (years result : Nat) : Prop :=
  sage = «rav-huna-b-r-yehoshua» ∧
    result = ((years + 1) % 100 + 2 * ((years + 1) / 100)) % 7

theorem reduceCenturies (y r : Nat)
    (h : cycle «rav-huna-b-r-yehoshua» y r) : r = (y + 1) % 7 := by
  unfold cycle at h
  omega

theorem discardCenturies (y r : Nat)
    (h : cycle «rav-huna-b-r-yehoshua» y r) :
    r = ((y + 1) % 100) % 7 ↔ ((y + 1) / 100) % 7 = 0 := by
  unfold cycle at h
  omega

theorem sameSuffixDifferentCycle (y first second : Nat)
    (h : cycle «rav-huna-b-r-yehoshua» y first)
    (k : cycle «rav-huna-b-r-yehoshua» (y + 100) second) :
    (y + 100) % 100 = y % 100 ∧ second ≠ first := by
  have a := reduceCenturies _ _ h
  have b := reduceCenturies _ _ k
  omega

/-- A date using the earlier epoch, and a date after dropping one millennium. -/
def elam (teacher : Person) (ordinary written : Nat) : Prop :=
  teacher = «rabbi-yose-b-chalafta» ∧ written = ordinary + 6

def exodus (objector : Person) (ordinary written : Nat) : Prop :=
  objector = «rav-aha-b-yaakov» ∧ written = (ordinary + 1000) % 1000

theorem rivalDate (year written current : Nat) (hy : year < 1000)
    (he : elam «rabbi-yose-b-chalafta» year written)
    (hx : exodus «rav-aha-b-yaakov» year current) :
    current = year ∧ written = current + 6 ∧
    ¬ exodus «rav-aha-b-yaakov» year written := by
  unfold elam at he
  unfold exodus at hx ⊢
  omega

theorem delayRequired (year written : Nat) (hy : year + 6 < 1000)
    (he : elam «rabbi-yose-b-chalafta» year written) :
    ∀ d : Nat, year + d < 1000 →
      (exodus «rav-aha-b-yaakov» (year + d) written ↔ d = 6) := by
  intro d hd
  unfold elam at he
  simp only [exodus, true_and]
  omega

end Talmud.EraYears
