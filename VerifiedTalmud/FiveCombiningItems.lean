import VerifiedTalmud.Catalog
/-! 16a:6. Count the flesh, fat, wine, fine flour and oil once each. Let the five amounts be measured in one unit and added. -/
namespace Talmud.FiveCombiningItems
open Catalog

def words : List String := ["ה\"ד", "ה'", "מעילות", "אמר", "שמואל", "כאותה", "ששנינו", "חמשה", "דברים", "בעולה", "מצטרפין", "הבשר", "והחלב", "והיין", "והסלת", "והשמן"]

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (a b c d e : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 5 = ["הבשר", "והחלב", "והיין", "והסלת", "והשמן"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d e t : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 4 = ["חמשה", "דברים", "בעולה", "מצטרפין"]) ∧
    (a + b + c + d + e = t → a ≤ t ∧ e ≤ t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveCombiningItems
