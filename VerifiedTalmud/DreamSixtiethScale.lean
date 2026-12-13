import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 57b:13. The mnemonic includes the relationship of a dream to prophecy as one sixtieth.
MODEL: Interpret the metaphor as a formal ratio of integral units only. No empirical measurement is inferred. Let d be the smaller representative quantity and p its corresponding whole.
-/
namespace Talmud.DreamSixtiethScale
open Catalog

def test (d p : Nat) := 60*d=p

theorem criterion (d p : Nat) (h : test d p) :
    p/60=d ∧ p%60=0 ∧ p-d=59*d := by
  simp [test] at * <;> omega

theorem boundary (d p e k : Nat) (h : test d p) :
    test (d+e) (p+k) ↔ k=60*e := by
  simp [test] at * <;> omega

end Talmud.DreamSixtiethScale
