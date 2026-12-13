import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 90a:14-16. Rabbi Zeira cites bread arranged after the Sabbath and left until the Sabbath after next.
MODEL: Number the six weekdays from one after Sabbath zero. Count elapsed days and require at least seven ending on a Sabbath. The public-visibility objection remains separate.
-/
namespace Talmud.TableInterval
open Catalog

def test (v : Person) (placed finish : Nat) := v=«rav-zera» ∧ placed+7≤finish ∧ finish%7=0

theorem firstValid (p d : Nat) (h : 1≤p) (k : p≤6) :
    test «rav-zera» p d ↔ 14≤d ∧ d%7=0 := by
  simp [test] at * <;> omega

theorem elapsed (p : Nat) (h : 1≤p) (k : p≤6) :
    test «rav-zera» p 14 ∧ 8≤14-p ∧ 14-p≤13 ∧ ¬test «rav-zera» p (p+7) := by
  simp [test] at * <;> omega

end Talmud.TableInterval
