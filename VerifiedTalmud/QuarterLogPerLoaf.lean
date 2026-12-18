import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 88b:2. Assume the twelve loaves of the High Priest’s griddle cakes, a number known from elsewhere and not stated here. Let l be the total in logs. Let h be the half log and q the quarter log in a common unit. -/
namespace Talmud.QuarterLogPerLoaf
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "חייא", "שבה", "היה", "מודד", "לחביתי", "כהן", "גדול", "רביעית", "שמן", "לכל", "חלה", "וחלה", "קרי", "עליה", "(ישעיהו", "מו,", "יא)", "מארץ", "מרחק", "איש", "עצתי:"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 1 = ["חייא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 17).take 3 = ["(ישעיהו", "מו,", "יא)"]) else
  false

theorem textualCase (n l : Nat) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-chiyya» = true ∧
     (words.drop 10).take 5 = ["רביעית", "שמן", "לכל", "חלה", "וחלה"]) ∧
    (n = 12 → 4*l = n → l = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h q : Nat) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-chiyya» = true ∧
     (words.drop 4).take 6 = ["שבה", "היה", "מודד", "לחביתי", "כהן", "גדול"]) ∧
    (h = 2*q → q + q = h)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.QuarterLogPerLoaf
