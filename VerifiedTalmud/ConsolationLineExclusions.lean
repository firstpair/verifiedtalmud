import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 19a:13. The reported minimum of ten consolers excludes mourners under either arrangement.
MODEL: Count all participants and the subset mourning independently of who moves.
-/
namespace Talmud.ConsolationLineExclusions
open Catalog

def test (n m : Nat) := 10≤n-m

def attribution13 : List String := ["אמר", "רב", "מנשיא", "בר", "עות", "שאילית", "את", "רבי", "יאשיה", "רבה", "בבית", "עלמין", "דהוצל", "ואמר", "לי", "אין", "שורה", "פחותה", "מעשרה", "בני", "אדם", "ואין", "אבלים", "מן", "המנין", "בין", "שאבלים", "עומדין", "וכל", "העם", "עוברין", "בין", "שאבלים", "עוברין", "וכל", "העם", "עומדין:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((attribution13.drop 6).take 4 = ["את", "רבי", "יאשיה", "רבה"]) else
  false

theorem criterion (n m k : Nat) :
    (participant «rabbi-yoshiah» = true) ∧
    (test (n+k) (m+k) ↔ test n m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n m k : Nat) (h : m≤n) :
    (participant «rabbi-yoshiah» = true) ∧
    (test (n+k) m ↔ 10-(n-m)≤k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ConsolationLineExclusions
