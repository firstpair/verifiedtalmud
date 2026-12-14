import VerifiedTalmud.Catalog
/-! 74a:9–10. Four were lacking (warming, bringing to the press, treading, drawing off); with warming done three remain, still more than the one or two actions after which Rav allows fixing the price. Where the buyer draws off the wine himself only two remain for the seller, so the price may be fixed. -/
namespace Talmud.GrapesLackingThreeActions
open Catalog

def paragraph9 : List String := ["ועל", "העביט", "של", "ענבים:", "והא", "מחוסר", "מכמר", "ועיולי", "לבי", "מעצרתא", "למידש", "ולמנגד", "כדתני", "רבי", "חייא", "על", "הכומר", "של", "זיתים", "הכא", "נמי", "על", "הכומר", "של", "ענבים"]
def paragraph10 : List String := ["והא", "מחוסרי", "תלת", "באתרא", "דההוא", "דזבין", "הוא", "דנגיד:"]

def words : List String := paragraph9 ++ paragraph10
abbrev remaining (lacking done : Nat) : Nat := lacking - done
abbrev mayFix (left : Nat) : Bool := decide (left ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 14).take 3 = ["חייא", "על", "הכומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 12).take 7 = ["כדתני", "רבי", "חייא", "על", "הכומר", "של", "זיתים"]) ∧
    (remaining 4 1 = 3 ∧ mayFix 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 28).take 5 = ["באתרא", "דההוא", "דזבין", "הוא", "דנגיד:"]) ∧
    (mayFix (remaining 3 1) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GrapesLackingThreeActions
