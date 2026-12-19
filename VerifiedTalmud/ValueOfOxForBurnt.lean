import VerifiedTalmud.Catalog
/-! 20b:5–6. Burnt offering. Nonsacred. -/
namespace Talmud.ValueOfOxForBurnt
open Catalog

def paragraph5 : List String := ["מי", "אלימא", "ממתניתין", "דאוקימנא", "דקאמר", "דמי", "ה\"נ", "דקאמר", "דמי"]
def paragraph6 : List String := ["והא", "מדסיפא", "דקאמר", "דמי", "רישא", "דלא", "קאמר", "דמי", "דקתני", "סיפא", "דמי", "שור", "עולה", "השור", "חולין", "ואין", "מועלין", "בו", "מת", "או", "נגנב", "אינו", "חייב", "באחריותו", "אבל", "חייב", "באחריות", "דמיו"]

def words : List String := paragraph5 ++ paragraph6
abbrev meila4878 : Bool := false

theorem textualCase  :
    ((words.drop 17).take 5 = ["דקתני", "סיפא", "דמי", "שור", "עולה"]) ∧
    (meila4878 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["השור", "חולין", "ואין", "מועלין", "בו"]) ∧
    (meila4878 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ValueOfOxForBurnt
