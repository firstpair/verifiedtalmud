import VerifiedTalmud.Catalog
/-! 51a:12–13. The square has a side of twice the limit. The circle is bounded here by three times the square of the radius, a lower figure than its true area. The first flag marks acceptance of the verbal analogy. The second marks the exclusion learned from the word “this,” which Rabbi Ḥanina ben Antigonos applies. -/
namespace Talmud.RoundOrSquareLimit
open Catalog

def paragraph12 : List String := ["אלפים", "אמה", "עגולות:", "ורבי", "חנינא", "בן", "אנטיגנוס", "מה", "נפשך", "אי", "אית", "ליה", "ג\"ש", "פיאות", "כתיבן", "אי", "לית", "ליה", "גזירה", "שוה", "אלפים", "אמה", "מנא", "ליה"]
def paragraph13 : List String := ["לעולם", "אית", "ליה", "גזירה", "שוה", "ושאני", "הכא", "דאמר", "קרא", "(במדבר", "לה,", "ה)", "זה", "יהיה", "להם", "מגרשי", "הערים", "לזה", "אתה", "נותן", "פיאות", "ואי", "אתה", "נותן", "פיאות", "לשובתי", "שבת"]

def words : List String := paragraph12 ++ paragraph13
abbrev cornersGiven (analogy excludedByThis : Bool) := analogy && !excludedByThis

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 3).take 4 = ["ורבי", "חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (limit side : Nat) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 0).take 3 = ["אלפים", "אמה", "עגולות:"]) ∧
    (limit = 2000 → side = 2 * limit → side * side = 16000000 ∧ 3 * (limit * limit) < side * side) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1
  subst h2
  decide

theorem consequence (a e : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 41).take 10 = ["לזה", "אתה", "נותן", "פיאות", "ואי", "אתה", "נותן", "פיאות", "לשובתי", "שבת"]) ∧
    (cornersGiven a e = true ↔ (a = true ∧ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

end Talmud.RoundOrSquareLimit
