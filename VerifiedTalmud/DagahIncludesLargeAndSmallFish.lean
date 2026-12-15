import VerifiedTalmud.Catalog
/-! 51b:7–8. From “the fish [dagah] in the river died” the Gemara concludes that dagah means both large and small fish, while vows follow common usage. Ravina (ravina-(i), Rav Ashi’s colleague) asks Rav Ashi about one who vows from tziḥin; the question is left unresolved. The flag marks an unresolved dilemma. -/
namespace Talmud.DagahIncludesLargeAndSmallFish
open Catalog

def paragraph7 : List String := ["הא", "לא", "קשיא", "דלמא", "פלטיה", "דג", "גדול", "ובלעיה", "דג", "קטן", "אלא", "(שמות", "ז,", "כא)", "והדגה", "אשר", "ביאור", "מתה", "קטנים", "מתו", "גדולים", "לא", "מתו", "אלא", "דגה", "משמע", "גדולים", "ומשמע", "קטנים", "ובנדרים", "הלך", "אחר", "לשון", "בני", "אדם:"]
def paragraph8 : List String := ["הנודר", "מן", "הצחנה", "כו':", "אמר", "ליה", "רבינא", "לרב", "אשי", "אמר", "הרי", "עלי", "ציחין", "מאי", "תיבעי:"]

def words : List String := paragraph7 ++ paragraph8
abbrev diedFish (large small : Bool) : Bool := large || small
abbrev asks (a b : Person) (unresolved : Bool) : Bool := decide (a = «ravina-(i)») && decide (b = «rav-ashi») && unresolved

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 41).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 42).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 5 = ["דגה", "משמע", "גדולים", "ומשמע", "קטנים"]) ∧
    (diedFish true false = true ∧ diedFish false true = true ∧ diedFish false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 9 = ["אמר", "ליה", "רבינא", "לרב", "אשי", "אמר", "הרי", "עלי", "ציחין"]) ∧
    (asks «ravina-(i)» «rav-ashi» u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.DagahIncludesLargeAndSmallFish
