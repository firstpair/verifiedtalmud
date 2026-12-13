import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 7:3:10. Hiyya bar Abba describes one seah of Arbel grain yielding six distinct equal measures. The current yield falls short of one for one.
MODEL: compare reported volumes, with a conditional additive extension to equal batches. Do not treat this as mass conservation.
-/
namespace Talmud.ArbelGrain
open Catalog

def oldYield (v : Person) (grain fine white dark bran coarse germ : Nat) :=
  v = «rabbi-chiyya-b-abba» ∧ fine=grain ∧ white=grain ∧ dark=grain ∧
    bran=grain ∧ coarse=grain ∧ germ=grain

theorem reduction (n a b c d e f today : Nat)
    (h : oldYield «rabbi-chiyya-b-abba» n a b c d e f) (k : today < n) :
    a+b+c+d+e+f - today > 5*n ∧ a+b+c > 3*today := by
  unfold oldYield at h
  omega

theorem incompleteComparison (n a b c d e f : Nat)
    (h : oldYield «rabbi-chiyya-b-abba» n a b c d e f) (p : 0 < n) :
    ∃ fine other, fine < n ∧ fine + other = a+b+c+d+e+f := by
  unfold oldYield at h
  exact ⟨n-1,5*n+1,by omega⟩

theorem pooled (n m a b c d e f x y z u v w : Nat)
    (h : oldYield «rabbi-chiyya-b-abba» n a b c d e f)
    (k : oldYield «rabbi-chiyya-b-abba» m x y z u v w) :
    oldYield «rabbi-chiyya-b-abba» (n+m) (a+x) (b+y) (c+z) (d+u) (e+v) (f+w) := by
  unfold oldYield at *
  grind

end Talmud.ArbelGrain
