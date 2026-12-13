import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 46a:5. Rabbi Abbahu connects chastisement through the rebellious son passage to a specific sanction.
MODEL: Use one-way transmission of the interpretation from the last verse to the first through both intermediate terms. No general license for further analogies.
-/
namespace Talmud.DefamerVerbalChain
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rabbi-abahu» ∧ ((d → c) ∧ (c → b) ∧ (b → a))

theorem criterion (a b c d : Prop) (q : test «rabbi-abahu» a b c d) (k : d) :
    a ∧ b ∧ c := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) (q : test «rabbi-abahu» a b c d) (k : ¬a) :
    ¬b ∧ ¬c ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.DefamerVerbalChain
