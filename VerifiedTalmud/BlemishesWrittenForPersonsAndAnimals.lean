import VerifiedTalmud.Catalog
/-! 43a:11–12. The flags mark blemishes that occur in persons and in animals. A blemish found only in animals, such as a hoof not cloven or threads, would then not be derived. Then a hunchback or a flattened nose, which occur only in persons, would not disqualify a priest; only blemishes common to both would be derived. -/
namespace Talmud.BlemishesWrittenForPersonsAndAnimals
open Catalog

def paragraph11 : List String := ["אהייא", "בהי", "ליכתב", "רחמנא", "אי", "כתב", "באדם", "הוה", "אמינא", "כל", "דפסול", "באדם", "פסול", "בבהמה", "קלוט", "וחוטין", "דליתנהו", "באדם", "בבהמה", "נמי", "לא", "ליפסלו"]
def paragraph12 : List String := ["ולכתוב", "רחמנא", "כולהו", "בבהמה", "הוה", "אמינא", "כל", "דפסול", "בבהמה", "פסול", "באדם", "גבן", "וחרום", "דליתנהו", "בבהמה", "באדם", "נמי", "לא", "לפסלו"]

def words : List String := paragraph11 ++ paragraph12
abbrev derivedFromOneList (inPersons inAnimals : Bool) : Bool := inPersons && inAnimals

theorem textualCase (x : Bool) :
    ((words.drop 14).take 8 = ["קלוט", "וחוטין", "דליתנהו", "באדם", "בבהמה", "נמי", "לא", "ליפסלו"]) ∧
    (derivedFromOneList false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    ((words.drop 33).take 8 = ["גבן", "וחרום", "דליתנהו", "בבהמה", "באדם", "נמי", "לא", "לפסלו"]) ∧
    (derivedFromOneList true false = false ∧ derivedFromOneList true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BlemishesWrittenForPersonsAndAnimals
