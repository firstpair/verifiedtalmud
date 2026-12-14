import VerifiedTalmud.Catalog
/-! 109b:7. The first flag marks Admon’s view, the second a path bought from a neighbour. Admon lets him take the shortest route. The Sages make him buy a path, even for a hundred maneh, or fly; without buying he has no path. -/
namespace Talmud.LostPathToTheField
open Catalog

def words : List String := ["מתני׳", "מי", "שהלך", "למדינת", "הים", "ואבדה", "דרך", "שדהו", "אדמון", "אומר", "ילך", "לו", "בקצרה", "וחכמים", "אומרים", "יקנה", "לו", "דרך", "במאה", "מנה", "או", "יפרח", "באויר:"]

abbrev hasPath (admonView buysPath : Bool) : Bool := admonView || buysPath

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 8).take 1 = ["אדמון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «admon» = true ∧
     (words.drop 8).take 5 = ["אדמון", "אומר", "ילך", "לו", "בקצרה"]) ∧
    (hasPath true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «admon» = true ∧
     (words.drop 15).take 5 = ["יקנה", "לו", "דרך", "במאה", "מנה"]) ∧
    (hasPath false false = false ∧ hasPath false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostPathToTheField
