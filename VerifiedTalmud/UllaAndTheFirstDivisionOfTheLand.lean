import VerifiedTalmud.Catalog
/-! 16a:2–3. Ulla transmits Rabbi Elazar’s comparison. With the required court size in place, importing all the additional features of the first division is strictly stronger whenever any one of the three is absent. Two models with seventy-one judges can disagree about every added condition. Consequently the court size alone cannot decide whether the whole proposed analogy holds. -/
namespace Talmud.UllaAndTheFirstDivisionOfTheLand
open Catalog

def paragraph2 : List String := ["עולא", "אמר", "רבי", "אלעזר", "בבאין", "על", "עסקי", "נחלות", "וכתחילתה", "של", "ארץ", "ישראל", "מה", "תחילתה", "שבעים", "ואחד", "אף", "כאן", "שבעים", "ואחד"]
def paragraph3 : List String := ["אי", "מה", "תחילתה", "קלפי", "אורים", "ותומים", "וכל", "ישראל", "אף", "כאן", "קלפי", "אורים", "ותומים", "וכל", "ישראל", "אלא", "מחוורתא", "כדרב", "מתנה"]

def words : List String := paragraph2 ++ paragraph3
def full (seventyOne lots oracle people : Bool) := seventyOne && lots && oracle && people

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav-matenah» then decide ((words.drop 37).take 2 = ["כדרב", "מתנה"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 12).take 8 = ["מה", "תחילתה", "שבעים", "ואחד", "אף", "כאן", "שבעים", "ואחד"] ∧
     (words.drop 20).take 8 = ["אי", "מה", "תחילתה", "קלפי", "אורים", "ותומים", "וכל", "ישראל"]) ∧
    (full true a b c = false ↔ a = false ∨ b = false ∨ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 28).take 7 = ["אף", "כאן", "קלפי", "אורים", "ותומים", "וכל", "ישראל"] ∧
     (words.drop 35).take 4 = ["אלא", "מחוורתא", "כדרב", "מתנה"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a b c d, f a = full a b c d) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h true true true true).symm.trans (h true false false false); contradiction

end Talmud.UllaAndTheFirstDivisionOfTheLand
