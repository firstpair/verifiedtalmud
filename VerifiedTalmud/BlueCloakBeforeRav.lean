import VerifiedTalmud.Catalog
/-! 39a:11–12. The first flag marks beginning the windings, the second ending them. One begins with white, of the kind of the corner, and ends with white too. The first flag marks a cloak entirely of sky-blue wool, the second sky-blue strings on it. He wore both. -/
namespace Talmud.BlueCloakBeforeRav
open Catalog

def paragraph11 : List String := ["תנא", "כשהוא", "מתחיל", "מתחיל", "בלבן", "הכנף", "מין", "כנף", "וכשהוא", "מסיים", "מסיים", "בלבן", "מעלין", "בקודש", "ולא", "מורידין"]
def paragraph12 : List String := ["רב", "ורבה", "בר", "בר", "חנה", "הוו", "יתבי", "הוה", "קא", "חליף", "ואזיל", "ההוא", "גברא", "דמיכסי", "גלימא", "דכולה", "תכלתא", "ורמי", "ליה", "תכלתא"]

def words : List String := paragraph11 ++ paragraph12
abbrev startsWhite (beginning ending : Bool) : Bool := beginning || ending
abbrev allBlue (cloakBlue blueStrings : Bool) : Bool := cloakBlue && blueStrings

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 16).take 1 = ["רב"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 17).take 4 = ["ורבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 1).take 4 = ["כשהוא", "מתחיל", "מתחיל", "בלבן"]) ∧
    (startsWhite true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 29).take 7 = ["דמיכסי", "גלימא", "דכולה", "תכלתא", "ורמי", "ליה", "תכלתא"]) ∧
    (allBlue true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BlueCloakBeforeRav
