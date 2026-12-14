import VerifiedTalmud.Catalog
/-! 17b:1–2. The flags record entering by the short route and turning an offering with a fork. Fix a non-priest and vary whether he turned the offering. -/
namespace Talmud.ShortRouteAndFork
open Catalog

def paragraph1 : List String := ["אלא", "אי", "אמרת", "דוקא", "גמירי", "היכי", "משכחת", "לה"]
def paragraph2 : List String := ["אמר", "אביי", "מאי", "קושיא", "משכחת", "לה", "כגון", "שבא", "בקצרה", "והפך", "בצינורא", "וכדרב", "הונא", "דאמר", "רב", "הונא", "זר", "שהפך", "בצינורא", "חייב", "מיתה"]

def words : List String := paragraph1 ++ paragraph2
abbrev abayeCase (shortRoute turned : Bool) := shortRoute && turned
abbrev hunaLiable (nonPriest turned : Bool) := nonPriest && turned

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 2 = ["אמר", "אביי"]) else
  if p = «rav-huna» then decide ((words.drop 19).take 2 = ["וכדרב", "הונא"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 14).take 5 = ["כגון", "שבא", "בקצרה", "והפך", "בצינורא"]) ∧
    (abayeCase s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 24).take 5 = ["זר", "שהפך", "בצינורא", "חייב", "מיתה"]) ∧
    (hunaLiable true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShortRouteAndFork
