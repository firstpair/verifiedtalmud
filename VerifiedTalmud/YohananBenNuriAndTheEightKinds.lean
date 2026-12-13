import VerifiedTalmud.Catalog
/-! 107b:2. Restrict attention to membership in the list and the additional skin qualification. Under Yohanan ben Nuri’s universal premise the second test excludes no listed kind. Agreement with membership at all eight indices is equivalent to there being no listed counterexample to the universal premise. This tests the logical reach of the premise, not the biology. -/
namespace Talmud.YohananBenNuriAndTheEightKinds
open Catalog

def words : List String := ["ואכתי", "לענין", "שבת", "לא", "פליגי", "והתניא", "הצד", "אחד", "מח'", "שרצים", "האמורים", "בתורה", "החובל", "בהן", "חייב", "בשרצים", "שיש", "להן", "עורות", "ואיזו", "היא", "חבורה", "שאינה", "חוזרת", "נצרר", "הדם", "אע\"פ", "שלא", "יצא", "רבי", "יוחנן", "בן", "נורי", "אומר", "ח'", "שרצים", "יש", "להן", "עורות"]

def covered (listed skin : Bool) := listed && skin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 30).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 15).take 4 = ["בשרצים", "שיש", "להן", "עורות"] ∧
     (words.drop 34).take 5 = ["ח'", "שרצים", "יש", "להן", "עורות"]) ∧
    ((l = true → s = true) ↔ covered l s = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (skin : Fin 8 → Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 7).take 5 = ["אחד", "מח'", "שרצים", "האמורים", "בתורה"] ∧
     (words.drop 29).take 10 = ["רבי", "יוחנן", "בן", "נורי", "אומר", "ח'", "שרצים", "יש", "להן", "עורות"]) ∧
    ((∀ i, covered true (skin i) = true) ↔ ¬ ∃ j, skin j = false) := by
  refine ⟨by decide, ?_⟩
  simp [covered]

end Talmud.YohananBenNuriAndTheEightKinds
