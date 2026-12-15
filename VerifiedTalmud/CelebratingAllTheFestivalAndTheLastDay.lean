import VerifiedTalmud.Catalog
/-! 9a:3–4. He may bring it through all seven days of Sukkot and the last Festival day, eight days in all; d is a day on which he brings it. The flag marks that the Festival passed. Once it passed he is not responsible for the offering: what is crooked cannot be made straight. -/
namespace Talmud.CelebratingAllTheFestivalAndTheLastDay
open Catalog

def paragraph3 : List String := ["מתני׳", "מי", "שלא", "חג", "ביו\"ט", "הראשון", "של", "חג", "חוגג", "את", "כל", "הרגל", "ויו\"ט", "האחרון", "של", "חג"]
def paragraph4 : List String := ["עבר", "הרגל", "ולא", "חג", "אינו", "חייב", "באחריותו", "על", "זה", "נאמר", "(קהלת", "א,", "טו)", "מעוות", "לא", "יוכל", "לתקון", "וחסרון", "לא", "יוכל", "להמנות"]

def words : List String := paragraph3 ++ paragraph4
abbrev makeupDays : Nat := 8
abbrev liableForLoss (festivalPassed : Bool) : Bool := !festivalPassed

theorem textualCase (d : Nat) :
    ((words.drop 8).take 8 = ["חוגג", "את", "כל", "הרגל", "ויו\"ט", "האחרון", "של", "חג"]) ∧
    (1 ≤ d → d ≤ makeupDays → d < 9) := by
  refine ⟨by decide, ?_⟩
  unfold makeupDays
  omega

theorem consequence (p : Bool) :
    ((words.drop 16).take 7 = ["עבר", "הרגל", "ולא", "חג", "אינו", "חייב", "באחריותו"]) ∧
    (liableForLoss true = false ∧ liableForLoss p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CelebratingAllTheFestivalAndTheLastDay
