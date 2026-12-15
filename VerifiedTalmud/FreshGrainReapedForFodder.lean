import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23a:7–8. The flags mark that the grain is new and that it was reaped as fodder. The mishna lets one reap new grain as fodder and feed it to animals. The flags mark that the verse says “your harvest” (it shall be yours) and that eating is forbidden. Rav Shemaya explains that “your harvest” keeps the harvest yours for benefit. -/
namespace Talmud.FreshGrainReapedForFodder
open Catalog

def paragraph7 : List String := ["והרי", "חדש", "דרחמנא", "אמר", "(ויקרא", "כג,", "יד)", "לחם", "וקלי", "וכרמל", "לא", "תאכלו", "עד", "עצם", "היום", "הזה", "ותנן", "קוצר", "לשחת", "ומאכיל", "לבהמה"]
def paragraph8 : List String := ["אמר", "רב", "שמעיה", "שאני", "התם", "דאמר", "קרא", "קצירכם", "קצירכם", "שלכם", "יהא", "ואידך", "קצירכם", "דכל", "ישראל", "משמע"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayFeedAnimals (newGrain reapedForFodder : Bool) : Bool := !newGrain || reapedForFodder
abbrev benefitAllowed (yoursVerse eatingForbidden : Bool) : Bool := yoursVerse || !eatingForbidden

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((words.drop 22).take 2 = ["רב", "שמעיה"]) else
  false

theorem textualCase (n r : Bool) :
    (inPassage «rav-shemaya» = true ∧
     (words.drop 17).take 4 = ["קוצר", "לשחת", "ומאכיל", "לבהמה"]) ∧
    (mayFeedAnimals n r = false ↔ n = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-shemaya» = true ∧
     (words.drop 29).take 3 = ["קצירכם", "שלכם", "יהא"]) ∧
    (benefitAllowed true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FreshGrainReapedForFodder
