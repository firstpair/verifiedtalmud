import VerifiedTalmud.Catalog
/-! 96b:6–7. Two primary labors, or two subcategories, done together make him liable twice; a primary labor with its own subcategory only once. The first flag marks a labor done in the Tabernacle, the second an important one. A labor that was in the Tabernacle and important is called primary. Rabbi Eliezer, who holds one liable for a subcategory alongside its primary, is Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.PrimaryAndSubcategoryOfferings
open Catalog

def paragraph6 : List String := ["נפקא", "מינה", "דאי", "עביד", "שתי", "אבות", "בהדי", "הדדי", "אי", "נמי", "שתי", "תולדות", "בהדי", "הדדי", "מיחייב", "תרתי", "ואי", "עביד", "אב", "ותולדה", "דידיה", "לא", "מיחייב", "אלא", "חדא"]
def paragraph7 : List String := ["ולר\"א", "דמחייב", "אתולדה", "במקום", "אב", "אמאי", "קרו", "לה", "אב", "ואמאי", "קרו", "לה", "תולדה", "הך", "דהואי", "במשכן", "חשיבא", "קרי", "לה", "אב", "הך", "דלא", "הואי", "במשכן", "חשיבא", "לא", "קרי", "לה", "אב", "אי", "נמי", "הך", "דכתיבא", "קרי", "אב", "והאי", "דלא", "כתיבא", "קרי", "תולדה"]

def words : List String := paragraph6 ++ paragraph7
abbrev offerings (separateFamilies : Bool) (count : Nat) : Nat := if separateFamilies then count else 1
abbrev isPrimary (inTabernacle important : Bool) : Bool := inTabernacle && important

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 25).take 2 = ["ולר\"א", "דמחייב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 9 = ["ואי", "עביד", "אב", "ותולדה", "דידיה", "לא", "מיחייב", "אלא", "חדא"]) ∧
    (offerings true 2 = 2 ∧ offerings false 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 7 = ["הך", "דהואי", "במשכן", "חשיבא", "קרי", "לה", "אב"]) ∧
    (isPrimary true true = true ∧ isPrimary false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PrimaryAndSubcategoryOfferings
