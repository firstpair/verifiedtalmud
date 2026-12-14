import VerifiedTalmud.Catalog
/-! 48a:20–21. Give each person four cubits and let o be the overlap, which cannot exceed four. Take three courtyards in a row, each open to the next. The outer two are the ones that do not adjoin each other. -/
namespace Talmud.OverlappingCubitsComparison
open Catalog

def paragraph20 : List String := ["היו", "שנים", "מקצת", "אמותיו", "של", "זה", "וכו':", "למה", "ליה", "למימר", "למה", "הדבר", "דומה"]
def paragraph21 : List String := ["הכי", "קאמר", "להו", "רבי", "שמעון", "לרבנן", "מכדי", "למה", "הדבר", "דומה", "לשלש", "חצירות", "הפתוחות", "זו", "לזו", "ופתוחות", "לר\"ה", "מאי", "שנא", "התם", "דפליגיתו", "ומ\"ש", "הכא", "דלא", "פליגיתו"]

def words : List String := paragraph20 ++ paragraph21


def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 3 = ["רבי", "שמעון", "לרבנן"]) else
  false

theorem textualCase (a b o : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["היו", "שנים", "מקצת", "אמותיו", "של", "זה"]) ∧
    (a = 4 → b = 4 → o ≤ a → a + b - o ≤ 8 ∧ 4 ≤ a + b - o) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n outer : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 6 = ["לשלש", "חצירות", "הפתוחות", "זו", "לזו", "ופתוחות"]) ∧
    (n = 3 → outer = 2 → n - outer = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OverlappingCubitsComparison
