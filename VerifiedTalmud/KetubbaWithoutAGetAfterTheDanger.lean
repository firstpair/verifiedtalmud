import VerifiedTalmud.Catalog
/-! 89a:3–5. The first flag says the case arose from the time of danger onward, when people hid their documents, the second that the ruling follows Rabban Shimon ben Gamliel. Only then is the get not required. He is taken as Rabban Shimon ben Gamliel of Usha, of the generation after the persecution. The first flag says the place writes marriage contracts, the second that the ruling follows Rav. Rav limits it to places without written ketubbot; Shmuel extends it even to places that write them. -/
namespace Talmud.KetubbaWithoutAGetAfterTheDanger
open Catalog

def paragraph3 : List String := ["רשב\"ג", "אומר", "מן", "הסכנה", "ואילך", "אשה", "גובה", "כתובתה", "שלא", "בגט", "ובעל", "חוב", "גובה", "שלא", "בפרוזבול:"]
def paragraph4 : List String := ["גמ׳", "ש\"מ", "כותבין", "שובר", "דאי", "אין", "כותבין", "שובר", "ליחוש", "דלמא", "מפקא", "לה", "לכתובתה", "וגביא", "בה"]
def paragraph5 : List String := ["אמר", "רב", "במקום", "שאין", "כותבין", "כתובה", "עסקי'", "ושמואל", "אמר", "אף", "במקום", "שכותבין", "כתובה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev collectsWithoutGet (afterDanger rsbgView : Bool) : Bool := afterDanger && rsbgView
abbrev getSuffices (placeWritesKetubba ravView : Bool) : Bool := !placeWritesKetubba || !ravView

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 2 = ["רשב\"ג", "אומר"]) else
  if p = «rav» then decide ((words.drop 30).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 37).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 8 = ["מן", "הסכנה", "ואילך", "אשה", "גובה", "כתובתה", "שלא", "בגט"]) ∧
    (collectsWithoutGet true true = true ∧ collectsWithoutGet false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 5 = ["במקום", "שאין", "כותבין", "כתובה", "עסקי'"]) ∧
    (getSuffices true true = false ∧ getSuffices false r = true ∧ getSuffices w false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.KetubbaWithoutAGetAfterTheDanger
