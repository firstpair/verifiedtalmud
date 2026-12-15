import VerifiedTalmud.Catalog
/-! 50b:4–5. The answer was that it was a wild rooster; the first flag marks a “wild” bird, the second a domestic hen that rebelled. A wild rooster is a non-kosher bird, whose carcass does not impart impurity. Abaye told them not to laugh: “wild” means a hen that rebelled and went off, a kosher bird whose carcass does impart impurity. -/
namespace Talmud.TheHenThatRebelled
open Catalog

def paragraph4 : List String := ["א\"ל", "אביי", "תרנגולת", "שביבנה", "מאי", "איכא", "למימר", "א\"ל", "תרנגול", "ברא", "הוה"]
def paragraph5 : List String := ["אחיכו", "עליה", "תרנגול", "ברא", "עוף", "טמא", "הוא", "ועוף", "טמא", "מי", "קמטמא", "אמר", "להו", "אביי", "גברא", "רבה", "אמר", "מילתא", "לא", "תחיכו", "עליה", "בתרנגולת", "שמרדה", "ומאי", "ברא", "דאיבראי", "ממרה"]

def words : List String := paragraph4 ++ paragraph5
abbrev imparts (wild rebelledHen : Bool) : Bool := !wild || rebelledHen

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 3 = ["תרנגול", "ברא", "הוה"]) ∧
    (imparts true false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 32).take 6 = ["בתרנגולת", "שמרדה", "ומאי", "ברא", "דאיבראי", "ממרה"]) ∧
    (imparts true true = true ∧ imparts false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheHenThatRebelled
