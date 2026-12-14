import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30a:6–9. Shmuel told the pot sellers to keep prices level or he would teach that ruling. He had not taught it because the place was Rav’s. He forbade the bread forever, even with salt. The last flag selects his view; the Gemara then begins an objection from bread kneaded with milk. -/
namespace Talmud.ShmuelsThreatAndTheGreasedOven
open Catalog

def paragraph6 : List String := ["ואזדא", "שמואל", "לטעמיה", "דאמר", "שמואל", "להנהו", "דמזבני", "כנדי", "אשוו", "זביני", "אכנדיכי", "ואי", "לא", "דרשינא", "לכו", "כרבי", "שמעון"]
def paragraph7 : List String := ["ולידרוש", "להו", "דהא", "שמואל", "כרבי", "שמעון", "סבירא", "ליה", "אתריה", "דרב", "הוה"]
def paragraph8 : List String := ["ההוא", "תנורא", "דטחו", "ביה", "טיחיא", "אסרה", "רבא", "בר", "אהילאי", "למיכלי'", "לריפתא", "אפי'", "במילחא", "לעולם", "דילמא", "אתי", "למיכליה", "בכותחא"]
def paragraph9 : List String := ["מיתיבי", "אין", "לשין", "את", "העיסה", "בחלב", "ואם", "לש", "כל", "הפת", "כולה", "אסורה", "מפני", "הרגל", "עבירה", "כיוצא", "בו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev willExpound (ravsPlace pricesUnfair : Bool) := !ravsPlace || pricesUnfair
abbrev breadForbidden (ovenGreased rekindled foreverView : Bool) := ovenGreased && (foreverView || !rekindled)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 3 = ["דאמר", "שמואל", "להנהו"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 2 = ["כרבי", "שמעון"]) else
  if p = «rav» then decide ((words.drop 25).take 3 = ["אתריה", "דרב", "הוה"]) else
  if p = «rava-b-ahilai» then decide ((words.drop 34).take 3 = ["רבא", "בר", "אהילאי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava-b-ahilai» = true ∧
     (words.drop 8).take 9 = ["אשוו", "זביני", "אכנדיכי", "ואי", "לא", "דרשינא", "לכו", "כרבי", "שמעון"] ∧
     (words.drop 25).take 3 = ["אתריה", "דרב", "הוה"]) ∧
    (willExpound true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava-b-ahilai» = true ∧
     (words.drop 40).take 6 = ["במילחא", "לעולם", "דילמא", "אתי", "למיכליה", "בכותחא"] ∧
     (words.drop 54).take 7 = ["כל", "הפת", "כולה", "אסורה", "מפני", "הרגל", "עבירה"]) ∧
    (breadForbidden true r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShmuelsThreatAndTheGreasedOven
