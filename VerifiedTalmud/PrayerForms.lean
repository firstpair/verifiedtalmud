import VerifiedTalmud.Catalog

namespace Talmud.PrayerForms
open Catalog

/- SOURCE: Jerusalem Berakhot 4:3:14–15. Two formulations of
מעין שמונה עשרה support different teachers. Rabbi Nahum is sent
to Rabbi Yannai b. Yishmael to ask about Shmuel's seven.

MODELING: encode the two stated lines of support. An implication
below concerning the supported reading says nothing about the
admissibility of any other text. A unit is a benediction, not a
petition, clause, or the concluding verse. -/
inductive Extract where | openings | endings
  deriving DecidableEq
open Extract

def supported (p : Person) (e : Extract) (units : Nat) :=
  (p = rav ∧ e = endings ∧ units = 18) ∨
  (p = «shmuel-(amora)» ∧ e = openings ∧ units = 7)

theorem recover (p : Person) (e : Extract) (n : Nat) (h : supported p e n) :
    (n = 7 ↔ p = «shmuel-(amora)») ∧ (e = endings ↔ p = rav) ∧
    (n = 18 ↔ e = endings) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide

theorem incompatible_counts (e f : Extract) (n m : Nat)
    (a : supported rav e n) (b : supported «shmuel-(amora)» f m) :
    e ≠ f ∧ n = m + 11 := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  simp [supported, ne, Ne.symm ne] at a b
  simp [a,b]

def answer (envoy respondent teacher : Person) (middle total : Nat) :=
  envoy = «rebbi-nahum» ∧ respondent = «rabbi-yannai-b-yishmael» ∧
  supported teacher openings total ∧ total = 3 + middle + 3

theorem central_count (teacher : Person) (middle total : Nat) :
    answer «rebbi-nahum» «rabbi-yannai-b-yishmael» teacher middle total ↔
      teacher = «shmuel-(amora)» ∧ middle = 1 ∧ total = 7 := by
  simp [answer, supported]
  grind

theorem same_frame (first last middle : Nat)
    (h : answer «rebbi-nahum» «rabbi-yannai-b-yishmael» «shmuel-(amora)» middle 7)
    (frame : first + middle + last = 7) :
    ∀ k, first + k + last = 18 ↔ k = middle + 11 := by
  have := (central_count _ _ _).mp h
  intro k
  omega

/- The two variants at "bless our years" are substitutions
within the same petition. An arbitrary unchanged context is
modeled by a prefix and suffix of words. -/
inductive Weather where | rain | dew
  deriving DecidableEq
open Weather

def insertion (p : Person) (season : Weather) (word : String) :=
  p = «rabbi-haggai» ∧ word = if season = rain then "בגשמי" else "בטללי"

theorem seasonal_variation (left right : List String) (s t : Weather) (x y : String)
    (a : insertion «rabbi-haggai» s x) (b : insertion «rabbi-haggai» t y) :
    (left ++ x :: right).length = (left ++ y :: right).length ∧
    (left ++ x :: right = left ++ y :: right ↔ s = t) := by
  simp [insertion] at a b
  subst x y
  cases s <;> cases t <;> simp <;> decide

end Talmud.PrayerForms
