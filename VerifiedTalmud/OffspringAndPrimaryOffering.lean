import VerifiedTalmud.Catalog
/-! 14a:5–8. The objection is that the offspring is an individual’s offering and yet makes no substitute. The first answer assigns the Mishnah to Rabbi Yehuda. Birds are set aside because the Mishnah speaks of animals, and a substitute because it speaks of the primary offering. -/
namespace Talmud.OffspringAndPrimaryOffering
open Catalog

def paragraph5 : List String := ["גמ׳", "קרבן", "יחיד", "עושה", "תמורה", "כו'", "וכללא", "הוא", "והרי", "עופות", "דקרבן", "יחיד", "ואין", "עושה", "תמורה", "כי", "קתני", "בבהמה", "קתני"]
def paragraph6 : List String := ["והרי", "ולד", "דקרבן", "יחיד", "הוא", "ואין", "עושה", "תמורה", "הא", "מני", "רבי", "יהודה", "היא", "דאמר", "הולד", "עושה", "תמורה"]
def paragraph7 : List String := ["והרי", "תמורה", "עצמה", "דקרבן", "יחיד", "היא", "ואין", "תמורה", "עושה", "תמורה", "כי", "קתני", "בעיקר", "זיבחא", "קתני"]
def paragraph8 : List String := ["השתא", "דאתית", "להכי", "אפילו", "תימא", "רבנן", "בעיקר", "זיבחא", "קתני"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev makesSubstitute (offspring viewOfRabbiYehuda : Bool) := !offspring || viewOfRabbiYehuda
abbrev taught (primaryOffering animal : Bool) := primaryOffering && animal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 3 = ["רבי", "יהודה", "היא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 7 = ["רבי", "יהודה", "היא", "דאמר", "הולד", "עושה", "תמורה"]) ∧
    (makesSubstitute true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (p a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 3 = ["בעיקר", "זיבחא", "קתני"]) ∧
    (taught p a = true ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.OffspringAndPrimaryOffering
