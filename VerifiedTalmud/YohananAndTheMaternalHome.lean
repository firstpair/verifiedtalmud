import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 87b:20–21. Model the four explanations as independently sufficient reasons for the same destination. Adding Rabbi Yohanan’s analogy changes that test only if none of the three earlier reasons is available. No function of the shared conclusion can recover whether the maternal analogy supplied the explanation, even restricting attention to the cases with exactly one of the first and last reasons. -/
namespace Talmud.YohananAndTheMaternalHome
open Catalog

def paragraph20 : List String := ["תני", "רבי", "חייא", "מאי", "דכתיב", "(איוב", "כח,", "כג)", "אלהים", "הבין", "דרכה", "והוא", "ידע", "את", "מקומה", "יודע", "הקדוש", "ברוך", "הוא", "את", "ישראל", "שאינן", "יכולין", "לקבל", "גזירות", "אכזריות", "אדום", "לפיכך", "הגלה", "אותם", "לבבל", "ואמר", "רבי", "אלעזר", "לא", "הגלה", "הקדוש", "ברוך", "הוא", "את", "ישראל", "לבבל", "אלא", "מפני", "שעמוקה", "כשאול", "שנאמר", "(הושע", "יג,", "יד)", "מיד", "שאול", "אפדם", "ממות", "אגאלם", "רבי", "חנינא", "אמר", "מפני", "שקרוב", "לשונם", "ללשון", "תורה"]
def paragraph21 : List String := ["רבי", "יוחנן", "אמר", "מפני", "ששיגרן", "לבית", "אמן", "משל", "לאדם", "שכעס", "על", "אשתו", "להיכן", "משגרה", "לבית", "אמה"]

def words : List String := paragraph20 ++ paragraph21
def reason (cruelty depth speech kin : Bool) := cruelty || depth || speech || kin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 63).take 2 = ["רבי", "יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((paragraph20.drop 5).take 1 = ["(איוב"]) else
  false

theorem textualCase (a b c : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 66).take 4 = ["מפני", "ששיגרן", "לבית", "אמן"] ∧
     (words.drop 58).take 5 = ["מפני", "שקרוב", "לשונם", "ללשון", "תורה"] ∧
     (words.drop 43).take 3 = ["מפני", "שעמוקה", "כשאול"]) ∧
    (reason a b c false ≠ reason a b c true ↔ a = false ∧ b = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence  :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 4 = ["לפיכך", "הגלה", "אותם", "לבבל"] ∧
     (words.drop 34).take 9 = ["לא", "הגלה", "הקדוש", "ברוך", "הוא", "את", "ישראל", "לבבל", "אלא"] ∧
     (words.drop 75).take 4 = ["להיכן", "משגרה", "לבית", "אמה"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ k, f (reason (!k) false false k) = k)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.YohananAndTheMaternalHome
