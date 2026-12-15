import VerifiedTalmud.Catalog
/-! 21b:10. Fix the finder’s entitlement in the public settings described. A counterexample to prior awareness requires no independent notice or effective check. Treat a timely pouch check as sufficient for presumed notice in this argument. Do not infer the actual time of every loss. -/
namespace Talmud.ThePouchAndAwarenessOfLostCoins
open Catalog

def words : List String := ["ת\"ש", "המוצא", "מעות", "בבתי", "כנסיות", "ובבתי", "מדרשות", "ובכל", "מקום", "שהרבים", "מצויין", "שם", "הרי", "אלו", "שלו", "מפני", "שהבעלים", "מתיאשין", "מהן", "והא", "לא", "ידע", "דנפל", "מיניה", "אמר", "רבי", "יצחק", "אדם", "עשוי", "למשמש", "בכיסו", "בכל", "שעה"]

abbrev counterexample (noticed checks : Bool) := !(noticed || checks)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 25).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase (n c : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 1).take 6 = ["המוצא", "מעות", "בבתי", "כנסיות", "ובבתי", "מדרשות"] ∧
     (words.drop 19).take 5 = ["והא", "לא", "ידע", "דנפל", "מיניה"]) ∧
    (counterexample n c = true ↔ n = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 24).take 9 = ["אמר", "רבי", "יצחק", "אדם", "עשוי", "למשמש", "בכיסו", "בכל", "שעה"]) ∧
    (counterexample n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ThePouchAndAwarenessOfLostCoins
