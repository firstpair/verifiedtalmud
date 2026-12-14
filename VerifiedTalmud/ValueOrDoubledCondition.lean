import VerifiedTalmud.Catalog
/-! 75a:8–11. Rav Ḥisda assigns the teaching to the view that she may give its value. Abaye limits that view to an item that no longer exists. That view requires a doubled condition, and here the husband did not double it. Rava then objects to this reading as well. -/
namespace Talmud.ValueOrDoubledCondition
open Catalog

def paragraph8 : List String := ["מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "אמר", "רב", "חסדא", "הא", "מני", "רשב\"ג", "היא", "דאמר", "תתן", "לו", "את", "דמיה", "ה\"נ", "אפשר", "דמפייסה", "ליה", "בדמי"]
def paragraph9 : List String := ["מתקיף", "לה", "אביי", "אימור", "דאמר", "רשב\"ג", "היכא", "דליתיה", "בעיניה", "היכא", "דאיתיה", "בעיניה", "מי", "אמר"]
def paragraph10 : List String := ["אלא", "אמר", "אביי", "הא", "מני", "ר\"מ", "היא", "דאמר", "בעינן", "תנאי", "כפול", "והכא", "הא", "לא", "כפליה", "לתנאיה"]
def paragraph11 : List String := ["מתקיף", "לה", "רבא", "טעמא", "דלא", "כפליה", "לתנאיה", "הא", "כפליה", "לתנאיה", "לא", "הוי", "גיטא", "מכדי", "כל", "תנאי", "מהיכא", "גמרינן", "להו", "מתנאי", "בני", "גד", "ובני", "ראובן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev valueSuffices (lenientView itemExtant : Bool) := lenientView && !itemExtant
abbrev binds (strictView doubled : Bool) := !strictView || doubled

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «abaye» then decide ((words.drop 23).take 3 = ["מתקיף", "לה", "אביי"]) else
  if p = «rava» then decide ((words.drop 53).take 3 = ["מתקיף", "לה", "רבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 5 = ["היכא", "דאיתיה", "בעיניה", "מי", "אמר"]) ∧
    (valueSuffices true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 3 = ["בעינן", "תנאי", "כפול"]) ∧
    (binds true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ValueOrDoubledCondition
