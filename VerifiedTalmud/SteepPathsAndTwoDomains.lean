import VerifiedTalmud.Catalog
/-! 22b:15–16. In Raḥava’s exchange with Rava, assume a valid partition under the Rabbis’ view. For the examples in question, public passage affects the impurity test independently of the Shabbat boundary. The path is described as steep in 22b:17. Model the two classifications, without inferring the halakha of every steep path or identifying the teaching with a single dissenting authority. -/
namespace Talmud.SteepPathsAndTwoDomains
open Catalog

def paragraph15 : List String := ["לא", "לעולם", "רבנן", "ורה\"ר", "לטומאה", "איצטריכא", "ליה"]
def paragraph16 : List String := ["ת\"ש", "שבילי", "בית", "גילגול", "וכיוצא", "בהן", "רשות", "היחיד", "לשבת", "ורה\"ר", "לטומאה"]

def words : List String := paragraph15 ++ paragraph16
def context22bp4 : List String := ["בעא", "מיניה", "רחבה", "מרבא", "תל", "המתלקט", "עשרה", "מתוך", "ארבע", "ורבים", "בוקעין", "בו", "חייבין", "עליו", "משום", "רה\"ר", "או", "אין", "חייבין", "עליו"]
def context22bp13 : List String := ["בבורות", "סלקא", "דעתך", "אלא", "לבורות", "רשות", "היחיד", "לשבת", "ורשות", "הרבים", "לטומאה"]
def context22bp17 : List String := ["ואיזהו", "שבילי", "בית", "גילגול", "אמרי", "דבי", "ר'", "ינאי", "כל", "שאין", "העבד", "יכול", "ליטול", "סאה", "של", "חיטין", "וירוץ", "לפני", "סרדיוט"]
def privateFor (shabbat partition publicUse : Bool) := if shabbat then partition else !publicUse
def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((context22bp4.drop 2).take 1 = ["רחבה"]) else
  if p = «rava» then decide ((context22bp4.drop 3).take 1 = ["מרבא"]) else
  false

theorem textualCase (used : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["לא", "לעולם", "רבנן", "ורה\"ר", "לטומאה", "איצטריכא", "ליה"]) ∧
    (((context22bp13.drop 5).take 6 = ["רשות", "היחיד", "לשבת", "ורשות", "הרבים", "לטומאה"] ∧ (context22bp17.drop 8).take 11 = ["כל", "שאין", "העבד", "יכול", "ליטול", "סאה", "של", "חיטין", "וירוץ", "לפני", "סרדיוט"]) ∧ (privateFor true true used = true ∧ (privateFor false true used = false ↔ used = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases used <;> decide

theorem consequence (p u : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 10 = ["שבילי", "בית", "גילגול", "וכיוצא", "בהן", "רשות", "היחיד", "לשבת", "ורה\"ר", "לטומאה"]) ∧
    (((context22bp13.drop 5).take 6 = ["רשות", "היחיד", "לשבת", "ורשות", "הרבים", "לטומאה"] ∧ (context22bp17.drop 8).take 11 = ["כל", "שאין", "העבד", "יכול", "ליטול", "סאה", "של", "חיטין", "וירוץ", "לפני", "סרדיוט"]) ∧ ((privateFor true p u = true ∧ privateFor false p u = false) ↔ p = true ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases u <;> decide

end Talmud.SteepPathsAndTwoDomains
