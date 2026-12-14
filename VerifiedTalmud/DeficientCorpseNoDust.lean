import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51b:5–7. Ulla bar Ḥanina teaches that it does not, nor earth caught with it, nor a burial area. The first flag marks a corpse, the second a missing part. Only a corpse can have decay that defiles; a living person never does. -/
namespace Talmud.DeficientCorpseNoDust
open Catalog

def paragraph5 : List String := ["תני", "עולא", "בר", "חנינא", "מת", "שחסר", "אין", "לו", "רקב", "ולא", "תפוסה", "ולא", "שכונת", "קברות"]
def paragraph6 : List String := ["מיתיבי", "לא", "אם", "אמרת", "במת", "שיש", "לו", "רוב", "ורובע", "או", "מלא", "תרווד", "רקב", "תאמר", "בחי", "שאין", "לו", "לא", "רוב", "ולא", "רובע", "ולא", "מלא", "תרווד", "רקב"]
def paragraph7 : List String := ["היכי", "דמי", "דארקיב", "חד", "אבר", "דכוותיה", "גבי", "מת", "אפי'", "חד", "אבר", "איכא", "רקב", "מי", "קתני", "הא", "מת", "הא", "קמ\"ל", "שום", "מת", "יש", "לו", "רקב", "שום", "חי", "אין", "לו", "רקב"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev hasRakav (dead missingPart : Bool) := dead && !missingPart

def inPassage (p : Person) : Bool :=
  if p = «ulla-b-hanina» then decide ((words.drop 0).take 4 = ["תני", "עולא", "בר", "חנינא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ulla-b-hanina» = true ∧
     (words.drop 4).take 5 = ["מת", "שחסר", "אין", "לו", "רקב"]) ∧
    (hasRakav d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d m : Bool) :
    (inPassage «ulla-b-hanina» = true ∧
     (words.drop 58).take 10 = ["שום", "מת", "יש", "לו", "רקב", "שום", "חי", "אין", "לו", "רקב"]) ∧
    (hasRakav false m = false ∧ (hasRakav d m = true ↔ (d = true ∧ m = false))) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

end Talmud.DeficientCorpseNoDust
