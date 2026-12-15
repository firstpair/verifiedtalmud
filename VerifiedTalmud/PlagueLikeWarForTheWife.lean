import VerifiedTalmud.Catalog
/-! 114b:17–18. Calamity 0 is a collapse, 1 snakes and scorpions, 2 plague. Like war, she says what she imagines, so she is not believed. The flag marks the first opinion. For a plague the two opinions differ; the second relies on the saying that no one dies before his time. The English here is shifted one paragraph after the chapter break, as expected. -/
namespace Talmud.PlagueLikeWarForTheWife
open Catalog

def paragraph17 : List String := ["מפולת", "הרי", "הוא", "כמלחמה", "דאמרה", "בדדמי", "שילוח", "נחשים", "ועקרבים", "הרי", "הן", "כמלחמה", "דאמרה", "בדדמי"]
def paragraph18 : List String := ["דבר", "אמרי", "לה", "הרי", "הוא", "כמלחמה", "ואמרי", "לה", "אינו", "כמלחמה", "אמרי", "לה", "הרי", "הוא", "כמלחמה", "דאמרי", "בדדמי", "ואמרי", "לה", "אינו", "כמלחמה", "דסמכי", "אדאמרי", "אינשי", "שב", "שנין", "הוה", "מותנא", "ואינש", "בלא", "שני", "לא", "אזיל"]

def words : List String := paragraph17 ++ paragraph18
abbrev believed (warLike : Bool) : Bool := !warLike
abbrev likeWar (calamity : Nat) (firstOpinion : Bool) : Bool := if calamity ≤ 1 then true else firstOpinion

theorem textualCase (f : Bool) :
    ((words.drop 0).take 6 = ["מפולת", "הרי", "הוא", "כמלחמה", "דאמרה", "בדדמי"]) ∧
    (likeWar 0 f = true ∧ believed (likeWar 1 f) = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 14).take 10 = ["דבר", "אמרי", "לה", "הרי", "הוא", "כמלחמה", "ואמרי", "לה", "אינו", "כמלחמה"]) ∧
    (likeWar 2 f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PlagueLikeWarForTheWife
