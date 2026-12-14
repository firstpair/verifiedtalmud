import VerifiedTalmud.Catalog
/-! 14b:18–19. His answer reads the later time as the one after the first after. Count the first interval and the one following. Count reaching under the pillow, taking the cloth and checking. -/
namespace Talmud.AfterTheTime
open Catalog

def paragraph18 : List String := ["איזהו", "אחר", "זמן", "וכו'", "ורמינהי", "איזהו", "אחר", "זמן", "פירש", "ר'", "אליעזר", "ברבי", "צדוק", "כדי", "שתושיט", "ידה", "תחת", "הכר", "או", "תחת", "הכסת", "ותטול", "עד", "ותבדוק", "בו"]
def paragraph19 : List String := ["אמר", "רב", "חסדא", "מאי", "אחר", "אחר", "אחר"]

def words : List String := paragraph18 ++ paragraph19


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 27).take 1 = ["חסדא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 28).take 4 = ["מאי", "אחר", "אחר", "אחר"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r t c : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 12 = ["כדי", "שתושיט", "ידה", "תחת", "הכר", "או", "תחת", "הכסת", "ותטול", "עד", "ותבדוק", "בו"]) ∧
    (r = 1 → t = 1 → c = 1 → r + t + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AfterTheTime
