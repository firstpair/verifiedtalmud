import VerifiedTalmud.Catalog
/-! 42a:11–12. Since at Sinai the Torah was strict with those who had an emission, she would count as one who sees, if one learns from Sinai. The flag marks learning from Sinai. Kind 0 is one with an emission, 1 a zav, 2 a leper. At Sinai only those with an emission were excluded, not the zavim and lepers, though they are more severe. -/
namespace Talmud.SinaiNoveltyForTheSeer
open Catalog

def paragraph11 : List String := ["איכא", "דאמרי", "לעולם", "לא", "שמיע", "ליה", "מתניתא", "והכי", "קמיבעיא", "ליה", "מדאחמיר", "רחמנא", "אבעלי", "קריין", "בסיני", "רואה", "הויא"]
def paragraph12 : List String := ["או", "דילמא", "לא", "גמרינן", "מסיני", "דחדוש", "הוא", "דהא", "זבין", "ומצורעים", "דחמירי", "ולא", "אחמיר", "בהו", "רחמנא"]

def words : List String := paragraph11 ++ paragraph12
abbrev seer (learnFromSinai : Bool) : Bool := learnFromSinai
abbrev excludedAtSinai (kind : Nat) : Bool := kind == 0

theorem textualCase  :
    ((words.drop 10).take 7 = ["מדאחמיר", "רחמנא", "אבעלי", "קריין", "בסיני", "רואה", "הויא"]) ∧
    (seer true = true ∧ seer false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 8 = ["דהא", "זבין", "ומצורעים", "דחמירי", "ולא", "אחמיר", "בהו", "רחמנא"]) ∧
    (excludedAtSinai 0 = true ∧ excludedAtSinai 1 = false ∧ excludedAtSinai 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinaiNoveltyForTheSeer
