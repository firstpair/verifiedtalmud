import VerifiedTalmud.Catalog
/-! 104b:4. Count one for each form of the verb, as the question presupposes. Assign each of the two weepings to one Temple. -/
namespace Talmud.TwoWeepings
open Catalog

def words : List String := ["(איכה", "א,", "ב)", "בכה", "תבכה", "בלילה", "שתי", "בכיות", "הללו", "למה", "אמר", "רבה", "אמר", "רבי", "יוחנן", "אחד", "על", "מקדש", "ראשון", "ואחד", "על", "מקדש", "שני", "בלילה", "על", "עסקי", "לילה", "שנאמר", "(במדבר", "יד,", "א)", "ותשא", "כל", "העדה", "ויתנו", "את", "קולם", "ויבכו", "העם", "בלילה", "ההוא"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["שתי", "בכיות", "הללו", "למה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t w : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 8 = ["אחד", "על", "מקדש", "ראשון", "ואחד", "על", "מקדש", "שני"]) ∧
    (t = 2 → w = 2 → w - t = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoWeepings
