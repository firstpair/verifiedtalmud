import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30a:13–14. The flags record that this partner took the dog and that the dog is worth more than one lamb, so the excess is spread over all of them. The first flag says the animal was a price rather than a fee, the second that the object was a dog. The price of a dog and the fee of a harlot are forbidden; the crossed cases are permitted. -/
namespace Talmud.DogsShareAmongTheLambs
open Catalog

def paragraph13 : List String := ["השותפין", "שחלקו", "אחד", "נטל", "כו'", "ניפוק", "חדא", "להדי", "כלבא", "והנך", "כולהו", "לישתרו", "הכא", "במאי", "עסקינן", "כגון", "דטפי", "דמי", "כלב", "מחד", "מינייהו", "והאי", "טיפונא", "דכלב", "שדי", "בכולהו"]
def paragraph14 : List String := ["אתנן", "כלב", "ומחיר", "זונה", "מותר", "כו'", "א\"ל", "רבא", "מפרזקיא", "לרב", "אשי"]

def words : List String := paragraph13 ++ paragraph14
abbrev forbiddenShare (takesDog dogWorthMore : Bool) := takesDog && dogWorthMore
abbrev forbiddenOffering (kindIsPrice objectIsDog : Bool) := (kindIsPrice && objectIsDog) || (!kindIsPrice && !objectIsDog)

def inPassage (p : Person) : Bool :=
  if p = «rava-of-parzika» then decide ((words.drop 33).take 3 = ["רבא", "מפרזקיא", "לרב"]) else
  if p = «rav-ashi» then decide ((words.drop 35).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava-of-parzika» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 6 = ["כגון", "דטפי", "דמי", "כלב", "מחד", "מינייהו"]) ∧
    (forbiddenShare true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (k d : Bool) :
    (inPassage «rava-of-parzika» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 5 = ["אתנן", "כלב", "ומחיר", "זונה", "מותר"]) ∧
    (forbiddenOffering k d = false ↔ k ≠ d) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases d <;> decide

end Talmud.DogsShareAmongTheLambs
