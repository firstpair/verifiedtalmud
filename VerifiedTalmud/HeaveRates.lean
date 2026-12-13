import VerifiedTalmud.Catalog

namespace Talmud.HeaveRates
open Catalog

/- SOURCE: Jerusalem Terumot 4:3:1–4. The rejected split between
1/30 and 1/60, Samuel's combined sixths, Levi's 1/50, and the House
of Shammai scale. The 10:1 conversion comes from the verse cited with
Levi bar Hina's observation. No formal claim about economic loss.
MODELING: All amounts are integers in a common fine unit. Interpret
Samuel as pooling EQUAL lots, not adding two proportions for one lot.
Keeping cross-products exact also detects when an integral share fails. -/

def conversion (citedWith : Person) (homer ephah : Nat) :=
  citedWith = «rebbi-levi-b-hina» ∧ homer = 10*ephah

def pooled (speaker : Person) (w b takeW takeB : Nat) :=
  speaker = «shmuel-(amora)» ∧ w = 30* takeW ∧ b = 60* takeB

theorem sixths (h e s : Nat) (units : conversion «rebbi-levi-b-hina» h e)
    (h₆ : e = 6*s) :
    pooled «shmuel-(amora)» h h (2*s) s ∧ 2*h = 40*(2*s+s) := by
  simp only [conversion, pooled, eq_self, true_and] at *
  omega

theorem equalLots (w b x y : Nat) (h : pooled «shmuel-(amora)» w b x y) :
    w+b = 40*(x+y) ↔ w = b := by
  unfold pooled at h
  omega

theorem imbalance (w b x y : Nat) (h : pooled «shmuel-(amora)» w b x y) :
    40*(x+y) > w+b ↔ w > b := by
  unfold pooled at h
  omega

def average (speaker : Person) (lot gift : Nat) :=
  speaker = «rabbi-levi» ∧ lot = 50*gift

theorem scaleGap (lot gift generous spare : Nat)
    (h : average «rabbi-levi» lot gift)
    (g : lot = 40*generous) (s : lot = 60*spare) :
    2*(generous - gift) = 3*(gift - spare) ∧
      (gift = spare ↔ lot = 0) := by
  unfold average at h
  omega

theorem lowerAverage (lot x y : Nat) (h : average «rabbi-levi» lot x)
    (k : pooled «shmuel-(amora)» lot lot (2*y) y) :
    5*(x+x) = 4*(2*y+y) ∧ (x+x < 2*y+y ↔ 0 < lot) := by
  unfold average at h
  unfold pooled at k
  omega

-- Bar Kappara's explicit interval, without making it exhaustive.
def covered (teacher : Person) (lot takeAmount : Nat) :=
  teacher = «bar-kappara» ∧ 50*takeAmount ≤ lot ∧ lot ≤ 60*takeAmount

theorem wholeInterval (lot lo hi x : Nat) (l : lot = 60*lo)
    (h : average «rabbi-levi» lot hi) :
    covered «bar-kappara» lot x ↔ lo ≤ x ∧ x ≤ hi := by
  unfold average at h
  simp only [covered, eq_self, true_and]
  omega

theorem oneMoreUnit (x : Nat) (h : 0 < x) :
    covered «bar-kappara» (60*x) x ∧ ¬ covered «bar-kappara» (61*x) x ∧
    (covered «bar-kappara» (61*x) (x+1) ↔ 5 ≤ x ∧ x ≤ 60) := by
  simp only [covered, eq_self, true_and]
  omega

end Talmud.HeaveRates
