import VerifiedTalmud.Catalog
/-! 83a:6. An excluded individual rules out universal permission. A permitted individual rules out universal prohibition. The argument checks the force of Yose’s proposed dichotomy. Agreement with one fixed person is sufficient for uniform status, even for an unbounded index of possible individuals. -/
namespace Talmud.YoseTheGalileanAndTheException
open Catalog

def words : List String := ["נענה", "רבי", "יוסי", "הגלילי", "ואמר", "היכן", "מצינו", "אסור", "לזה", "ומותר", "לזה", "האסור", "אסור", "לכל", "והמותר", "מותר", "לכל", "הא", "למדת", "שאין", "זה", "כריתות"]

def uniform (allowed : Nat → Prop) := (∀ i, allowed i) ∨ (∀ i, ¬ allowed i)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (a : Nat → Prop) (i j : Nat) (hi : ¬ a i) (hj : a j) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 7).take 4 = ["אסור", "לזה", "ומותר", "לזה"] ∧
     (words.drop 11).take 6 = ["האסור", "אסור", "לכל", "והמותר", "מותר", "לכל"]) ∧
    (¬ uniform a) := by
  refine ⟨by decide, ?_⟩
  rintro (h | h)
  · exact hi (h i)
  · exact h j hj

theorem consequence (a : Nat → Prop) (i : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 11).take 3 = ["האסור", "אסור", "לכל"] ∧
     (words.drop 14).take 3 = ["והמותר", "מותר", "לכל"] ∧
     (words.drop 19).take 3 = ["שאין", "זה", "כריתות"]) ∧
    (uniform a ↔ ∀ j, a j ↔ a i) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro (h | h) j
    · exact iff_of_true (h j) (h i)
    · exact iff_of_false (h j) (h i)
  · intro h; by_cases k : a i
    · exact Or.inl (fun j => (h j).mpr k)
    · exact Or.inr (fun j l => k ((h j).mp l))

end Talmud.YoseTheGalileanAndTheException
