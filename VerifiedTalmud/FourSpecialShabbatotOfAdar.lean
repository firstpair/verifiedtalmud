import VerifiedTalmud.Catalog
/-! 29a:17–18. Shabbatot are counted from the New Moon of Adar; portions 1 to 4 are Shekalim, Zakhor, the Red Heifer and This Month, and 0 the regular order. The first reads Shekalim. The second to fourth Shabbatot read the other three portions; on the fifth they return to the regular order. -/
namespace Talmud.FourSpecialShabbatotOfAdar
open Catalog

def paragraph17 : List String := ["מתני׳", "ר\"ח", "אדר", "שחל", "להיות", "בשבת", "קורין", "בפרשת", "שקלים", "חל", "להיות", "בתוך", "השבת", "מקדימין", "לשעבר", "ומפסיקין", "לשבת", "אחרת"]
def paragraph18 : List String := ["בשניה", "זכור", "בשלישית", "פרה", "אדומה", "ברביעית", "החודש", "הזה", "לכם", "בחמישית", "חוזרין", "לכסדרן"]

def words : List String := paragraph17 ++ paragraph18
abbrev portion (shabbat : Nat) : Nat := if shabbat ≤ 4 then shabbat else 0

theorem textualCase  :
    ((words.drop 6).take 3 = ["קורין", "בפרשת", "שקלים"]) ∧
    (portion 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 3 = ["בחמישית", "חוזרין", "לכסדרן"]) ∧
    (portion 4 = 4 ∧ portion 5 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourSpecialShabbatotOfAdar
