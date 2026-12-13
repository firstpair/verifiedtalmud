import VerifiedTalmud.Catalog
/-! Ketubot 61b:10 and Jerusalem Ketubot 5:7:1.
SOURCE: the clause attributed to Rabbi Eliezer in the two Hebrew
readings and both unedited English versions. MODEL: parse exact phrases,
including the attribution. Count completed intervals from a common origin
in whole months, not dates or a ruling for an individual. -/
namespace Talmud.SailorInterval
open Catalog

def eastHe : List String := ["הספנים", "אחת", "לששה", "חדשים", "דברי", "רבי", "אליעזר:"]
def westHe : List String := ["הַסַּפָּנִין", "אַחַת", "לְשִׁשָּׁה", "חֲדָשִׁים", "דִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר."]

def eastEn : List String :=
  ["sailors","once","every","six","months.","This","is","the","statement","of","Rabbi","Eliezer."]
def westEn : List String :=
  ["sailors","once","in","three","months,","the","words","of","Rebbi","Eliezer."]
def parse : List String → Option (Person × Nat)
  | ["הספנים","אחת","לששה","חדשים","דברי","רבי","אליעזר:"]
  | ["הַסַּפָּנִין","אַחַת","לְשִׁשָּׁה","חֲדָשִׁים","דִּבְרֵי","רִבִּי","אֱלִיעֶזֶר."]
  | ["sailors","once","every","six","months.","This","is","the","statement","of","Rabbi","Eliezer."] => some («rabbi-eliezer-b-hyrcanus»,6)
  | ["sailors","once","in","three","months,","the","words","of","Rebbi","Eliezer."] => some («rabbi-eliezer-b-hyrcanus»,3)
  | _ => none

theorem parallel : parse eastHe=some («rabbi-eliezer-b-hyrcanus»,6) ∧ parse westHe=some («rabbi-eliezer-b-hyrcanus»,6) ∧
    parse eastEn=some («rabbi-eliezer-b-hyrcanus»,6) ∧ parse westEn=some («rabbi-eliezer-b-hyrcanus»,3) := by decide

def count (p : Person) (xs : List String) (months n : Nat) :=
  ∃ period, parse xs=some (p,period) ∧ n=months/period

theorem compareReadings (m a b : Nat) :
    count «rabbi-eliezer-b-hyrcanus» westHe m a ∧ count «rabbi-eliezer-b-hyrcanus» westEn m b ↔
      a=m/6 ∧ b=m/3 := by simp [count,parallel]

theorem divergence (m a b : Nat)
    (h : count «rabbi-eliezer-b-hyrcanus» westHe m a) (j : count «rabbi-eliezer-b-hyrcanus» westEn m b) :
    (a=b ↔ m<3) ∧ (b=2*a ∨ b=2*a+1) := by
  obtain ⟨rfl,rfl⟩ := (compareReadings _ _ _).mp ⟨h,j⟩
  omega

theorem firstMismatch : count «rabbi-eliezer-b-hyrcanus» westHe 3 0 ∧ count «rabbi-eliezer-b-hyrcanus» westEn 3 1 ∧
    count «rabbi-eliezer-b-hyrcanus» eastHe 3 0 ∧ count «rabbi-eliezer-b-hyrcanus» eastEn 3 0 := by
  simp [count,parallel]

theorem year (y : Nat) :
    count «rabbi-eliezer-b-hyrcanus» westHe (12*y) (2*y) ∧ count «rabbi-eliezer-b-hyrcanus» westEn (12*y) (4*y) := by
  rw [compareReadings]
  omega

end Talmud.SailorInterval
