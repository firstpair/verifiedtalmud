import VerifiedTalmud.Catalog
/-! 59b:11. Read the tradition recounted after the announcement from Rabban Gamliel’s house as a distinction in susceptibility to closure. Model an actual closure as possible only for a gate that may close. The all-open state satisfies this constraint. -/
namespace Talmud.TheExceptionAmongTheGates
open Catalog

def words : List String := ["אשכחתיה", "דנפל", "על", "אנפיה", "אמרה", "ליה", "קום", "קטלית", "לאחי", "אדהכי", "נפק", "שיפורא", "מבית", "רבן", "גמליאל", "דשכיב", "אמר", "לה", "מנא", "ידעת", "אמרה", "ליה", "כך", "מקובלני", "מבית", "אבי", "אבא", "כל", "השערים", "ננעלים", "חוץ", "משערי", "אונאה"]

inductive Gate where | mistreatment | other deriving DecidableEq
abbrev mayClose (g : Gate) := g ≠ .mistreatment

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 13).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (g : Gate) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 27).take 6 = ["כל", "השערים", "ננעלים", "חוץ", "משערי", "אונאה"]) ∧
    (¬ mayClose g ↔ g = .mistreatment) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 18).take 2 = ["מנא", "ידעת"] ∧
     (words.drop 30).take 3 = ["חוץ", "משערי", "אונאה"]) ∧
    (∃ closed : Gate → Bool, (∀ g, closed g = true → mayClose g) ∧ closed .other = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => false, fun _ h => by contradiction, rfl⟩

end Talmud.TheExceptionAmongTheGates
