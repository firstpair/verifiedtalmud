import VerifiedTalmud.Catalog
/-! 91b:17–18. The flags mark the view that the palges is a creature of its own and a verse that includes a doubtful case. On Rabbi Yoḥanan’s view the verse includes a creature, which is acceptable. For him the palges is a doubt, and a verse is not needed to include a doubt, so the verse remains unexplained. -/
namespace Talmud.PalgesCreatureOrDoubt
open Catalog

def paragraph17 : List String := ["הניחא", "לר'", "יוחנן", "דאמר", "בריה", "הוא", "דתנן", "הקריבו", "מביא", "עליו", "נסכי", "איל", "ואינו", "עולה", "לו", "מזבחו", "ואמר", "ר'", "יוחנן", "או", "לאיל", "לרבות", "את", "הפלגס"]
def paragraph18 : List String := ["אלא", "לבר", "פדא", "דאמר", "מייתי", "ומתני", "דספיקא", "הוא", "אצטריך", "קרא", "לרבויי", "ספיקא"]

def words : List String := paragraph17 ++ paragraph18
abbrev verseIncludes (separateCreature verseForDoubt : Bool) := separateCreature || verseForDoubt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["לר'", "יוחנן", "דאמר"]) else
  if p = «bar-padda» then decide ((words.drop 25).take 2 = ["לבר", "פדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-padda» = true ∧
     (words.drop 0).take 6 = ["הניחא", "לר'", "יוחנן", "דאמר", "בריה", "הוא"]) ∧
    (verseIncludes true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-padda» = true ∧
     (words.drop 24).take 12 = ["אלא", "לבר", "פדא", "דאמר", "מייתי", "ומתני", "דספיקא", "הוא", "אצטריך", "קרא", "לרבויי", "ספיקא"]) ∧
    (verseIncludes false false = false ∧ (verseIncludes false d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PalgesCreatureOrDoubt
