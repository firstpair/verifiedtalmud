import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 45a:5–6. The flags mark the view that the hymen is removed only after three years, a wound within three healing at once, and the absence of blood after three. On the first view, no blood after three shows that another man came to her. If a wound inflicted within three years heals at once, the absence of blood after three again points to another man, whichever view of the hymen is right; so the two views do not differ in this case. -/
namespace Talmud.HymenThatMayHealAtOnce
open Catalog

def paragraph5 : List String := ["אלא", "אי", "אמרת", "אתצודי", "הוא", "דלא", "מתצדי", "עד", "לאחר", "ג'", "הא", "אחר", "בא", "עליה", "מאי"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "חייא", "בריה", "דרב", "איקא", "ומאן", "לימא", "לן", "דמכה", "שבתוך", "ג'", "אינה", "חוזרת", "לאלתר", "שמא", "חוזרת", "לאלתר", "והא", "אחר", "בא", "עליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev anotherCame (removedOnlyAfterThree healsAtOnce noBloodAfterThree : Bool) : Bool := noBloodAfterThree && (removedOnlyAfterThree || healsAtOnce)

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-son-of-rav-ika» then decide ((words.drop 17).take 5 = ["רב", "חייא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (h n : Bool) :
    (inPassage «rav-hiyya-son-of-rav-ika» = true ∧
     (words.drop 3).take 6 = ["אתצודי", "הוא", "דלא", "מתצדי", "עד", "לאחר"] ∧
     (words.drop 10).take 4 = ["הא", "אחר", "בא", "עליה"]) ∧
    (anotherCame true h n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases n <;> decide

theorem consequence (o h n : Bool) :
    (inPassage «rav-hiyya-son-of-rav-ika» = true ∧
     (words.drop 31).take 7 = ["שמא", "חוזרת", "לאלתר", "והא", "אחר", "בא", "עליה"]) ∧
    (anotherCame o true n = anotherCame true h n) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases h <;> cases n <;> decide

end Talmud.HymenThatMayHealAtOnce
