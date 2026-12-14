import VerifiedTalmud.Catalog
/-! 39a:2–3. The first flag marks a false oath, the second repentance. Of all other transgressions it is said “and will clear”; here, “will not clear”. Levels: 1 the sinner, 2 his family, 3 the whole world. For other sins he alone is punished; for a false oath his family and the whole world. -/
namespace Talmud.VainOathFromHimAndTheWorld
open Catalog

def paragraph2 : List String := ["וכל", "עבירות", "שבתורה", "נאמר", "בהן", "ונקה", "וכאן", "נאמר", "לא", "ינקה", "וכל", "עבירות", "שבתורה", "נפרעין", "ממנו", "וכאן", "ממנו", "וממשפחתו", "שנאמר", "(קהלת", "ה,", "ה)", "אל", "תתן", "את", "פיך", "לחטיא", "את", "בשרך", "ואין", "בשרו", "אלא", "קרובו", "שנאמר", "(ישעיהו", "נח,", "ז)", "ומבשרך", "לא", "תתעלם"]
def paragraph3 : List String := ["וכל", "עבירות", "שבתורה", "נפרעין", "ממנו", "וכאן", "ממנו", "ומכל", "העולם", "כולו", "שנאמר", "(הושע", "ד,", "ב)", "אלה", "וכחש"]

def words : List String := paragraph2 ++ paragraph3
abbrev clearedByRepentance (vainOath repented : Bool) := repented && !vainOath
abbrev reach (vainOath : Bool) : Nat := if vainOath then 3 else 1

theorem textualCase (r : Bool) :
    ((words.drop 6).take 4 = ["וכאן", "נאמר", "לא", "ינקה"]) ∧
    (clearedByRepentance true r = false ∧ clearedByRepentance false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 45).take 5 = ["וכאן", "ממנו", "ומכל", "העולם", "כולו"]) ∧
    (reach true = 3 ∧ reach false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VainOathFromHimAndTheWorld
