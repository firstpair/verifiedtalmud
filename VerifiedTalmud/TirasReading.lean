import VerifiedTalmud.Catalog
/-! Yoma 10a:2,7–9. Model only the listed sons needed for
the contrast and the last position in Genesis 10:2. The move from last
listed to youngest is an interpretive premise, not a theorem of birth order. -/
namespace Talmud.TirasReading
open Catalog

def place (father child : Person) (i : Nat) := father = «yefet» ∧
  ((child = «magog» ∧ i = 2) ∨ (child = «madai» ∧ i = 3) ∨ (child = «tiras» ∧ i = 7))
def persia (reader child : Person) := reader = «rav-yosef-b-chiyya» ∧ child = «tiras»
theorem last (p : Person) : place «yefet» p 7 ↔ p = «tiras» := by simp [place]
theorem matching (p : Person) : place «yefet» p 7 ↔ persia «rav-yosef-b-chiyya» p := by simp [last,persia]
theorem neighbors (a b : Nat) (h : place «yefet» «magog» a) (g : place «yefet» «madai» b) : b=a+1 := by
  simp [place,show «magog» ≠ «tiras» by decide,show «magog» ≠ «madai» by decide] at h
  simp [place,show «madai» ≠ «tiras» by decide,show «madai» ≠ «magog» by decide] at g
  omega
theorem afterMadai (p : Person) (i : Nat) (h : place «yefet» p i) :
    3 < i ↔ persia «rav-yosef-b-chiyya» p := by
  have : «magog» ≠ «tiras» := by decide
  have : «madai» ≠ «tiras» := by decide
  unfold place persia at *
  grind

end Talmud.TirasReading
