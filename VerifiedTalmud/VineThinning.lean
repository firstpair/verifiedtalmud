import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 5:1:3. Zeira starts with a nine-by-seven arrangement and retains alternating rows and columns. The text reports twenty and then ten remaining.
MODEL: start at the first line of each axis. Count only the first thinning geometrically. Make no reconstruction of the unclear second removal.
-/
namespace Talmud.VineThinning
open Catalog

def kept (v : Person) (rows columns n : Nat) :=
  v = «rav-zera» ∧ n=((rows+1)/2)*((columns+1)/2)

theorem doubled (r c k : Nat) :
    kept «rav-zera» (2*r+1) (2*c+1) k ↔ k=(r+1)*(c+1) := by
  have a : (2*r+1+1)/2=r+1 := by omega
  have b : (2*c+1+1)/2=c+1 := by omega
  simp [kept,a,b]

theorem recoverWidth (c n : Nat) (h : kept «rav-zera» 9 c n) :
    (n=20 ↔ c=7 ∨ c=8) ∧ (10≤n ↔ 3≤c) := by
  simp [kept] at h
  omega

theorem remaining (n removed : Nat) (h : kept «rav-zera» 9 7 n) (r : removed≤n) :
    (n-removed≥10 ↔ removed≤10) ∧
      (n-removed=10 ↔ 2*removed=n) := by
  simp [kept] at h
  omega

end Talmud.VineThinning
