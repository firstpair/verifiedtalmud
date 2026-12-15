import VerifiedTalmud.Catalog
/-! 30a:4–5. The numbers are the twenty-eight immersions already explained and the seven nights of the fifth week. Together they give thirty-five. The numbers are full weeks and half-weeks. Three weeks and then eight and a half more cover the eighty days of Beit Shammai; ten weeks are more than needed. -/
namespace Talmud.ThirtyFiveImmersionsAndEightAndAHalfWeeks
open Catalog

def paragraph4 : List String := ["עשרים", "ותמניא", "כדאמרן", "הך", "שבוע", "ה'", "מטבלינן", "כל", "ליליא", "וליליא", "אימר", "סוף", "נדה", "היא"]
def paragraph5 : List String := ["י'", "שבועין", "למה", "לי", "בתמניא", "ופלגא", "סגי"]

def words : List String := paragraph4 ++ paragraph5
abbrev hillelImmersions (base fifthWeekNights : Nat) : Nat := base + fifthWeekNights
abbrev daysCovered (fullWeeks halfWeeks : Nat) : Nat := fullWeeks * 7 + halfWeeks * 7 / 2

theorem textualCase  :
    ((words.drop 0).take 3 = ["עשרים", "ותמניא", "כדאמרן"]) ∧
    (hillelImmersions 28 7 = 35) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 3 = ["בתמניא", "ופלגא", "סגי"]) ∧
    (daysCovered 3 17 = 80 ∧ daysCovered 3 20 > 80) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirtyFiveImmersionsAndEightAndAHalfWeeks
