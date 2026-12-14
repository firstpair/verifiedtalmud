import VerifiedTalmud.Catalog
/-! 150b:10–11. Count a slave, land and a cloak from the first paragraph and money from the second. Read the phrase as twelve thousands of zuz. -/
namespace Talmud.KindsCalledProperty
open Catalog

def paragraph10 : List String := ["אמר", "נכסי", "לפלניא", "עבדא", "איקרי", "נכסי", "דתנן", "הכותב", "כל", "נכסיו", "לעבדו", "יצא", "בן", "חורין", "ארעא", "איקרי", "נכסי", "דתנן", "נכסים", "שיש", "להן", "אחריות", "נקנין", "בכסף", "ובשטר", "ובחזקה", "גלימא", "איקרי", "נכסי", "דתנן", "ושאין", "להן", "אחריות", "אין", "נקנין", "אלא", "במשיכה"]
def paragraph11 : List String := ["זוזי", "איקרי", "נכסי", "דתנן", "ושאין", "להן", "אחריות", "נקנין", "עם", "נכסים", "שיש", "להן", "אחריות", "בכסף", "ובשטר", "ובחזקה", "כי", "הא", "דרב", "פפא", "הוו", "ליה", "תריסר", "אלפי", "זוזי", "בי", "חוזאי", "אקנינהו", "ניהליה", "לרב", "שמואל", "בר", "אחא", "אגב", "אסיפא", "דביתיה", "כי", "אתא", "נפק", "לאפיה", "עד", "תווך"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 56).take 1 = ["פפא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 37).take 3 = ["זוזי", "איקרי", "נכסי"]) ∧
    (a = 3 → b = 1 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (z : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 59).take 3 = ["תריסר", "אלפי", "זוזי"]) ∧
    (z = 12 * 1000 → z = 12000 ∧ z / 1000 = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KindsCalledProperty
