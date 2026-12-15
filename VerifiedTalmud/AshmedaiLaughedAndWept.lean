import VerifiedTalmud.Catalog
/-! 68b:11–12. He knew the groom would die within thirty days and the widow would have to wait thirteen years for a newborn yavam to grow up. With a yavam aged 0 the wait is 13 years. That man did not have seven days to live: shoes for seven years (2555 days) outlast him, while seven days do not. -/
namespace Talmud.AshmedaiLaughedAndWept
open Catalog

def paragraph11 : List String := ["מאי", "טעמא", "כי", "חזיתיה", "לההוא", "חדוותא", "בכית", "אמר", "ליה", "בעי", "מימת", "גברא", "בגו", "תלתין", "יומין", "ובעיא", "מינטר", "ליבם", "קטן", "תליסרי", "שנין"]
def paragraph12 : List String := ["מאי", "טעמא", "כי", "שמעתיה", "לההוא", "גברא", "דאמר", "ליה", "לאושכפא", "עביד", "לי", "מסאני", "לשב", "שנין", "אחיכת", "אמר", "ליה", "ההוא", "שבעה", "יומי", "לית", "ליה", "מסאני", "לשב", "שנין", "בעי"]

def words : List String := paragraph11 ++ paragraph12
abbrev waitYears (yavamAge : Nat) : Nat := 13 - yavamAge
abbrev outlives (daysLeft daysNeeded : Nat) : Bool := decide (daysNeeded ≤ daysLeft)

theorem textualCase  :
    ((words.drop 15).take 6 = ["ובעיא", "מינטר", "ליבם", "קטן", "תליסרי", "שנין"]) ∧
    (waitYears 0 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 4 = ["שבעה", "יומי", "לית", "ליה"]) ∧
    (outlives 7 2555 = false ∧ outlives 7 7 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshmedaiLaughedAndWept
