import VerifiedTalmud.Catalog
/-! 23b:4–5. Not without ten. Ten. -/
namespace Talmud.ThingsRequiringTen
open Catalog

def paragraph4 : List String := ["מתני׳", "אין", "פורסין", "על", "שמע", "ואין", "עוברין", "לפני", "התיבה", "ואין", "נושאין", "את", "כפיהם", "ואין", "קורין", "בתורה", "ואין", "מפטירין", "בנביא"]
def paragraph5 : List String := ["ואין", "עושין", "מעמד", "ומושב", "ואין", "אומרים", "ברכת", "אבלים", "ותנחומי", "אבלים", "וברכת", "חתנים", "ואין", "מזמנין", "בשם", "פחות", "מעשרה", "ובקרקעות", "תשעה", "וכהן", "ואדם", "כיוצא", "בהן:"]

def words : List String := paragraph4 ++ paragraph5
abbrev quorum5049 : Nat := 10

theorem textualCase  :
    ((words.drop 1).take 4 = ["אין", "פורסין", "על", "שמע"]) ∧
    (quorum5049 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 5 = ["ואין", "מזמנין", "בשם", "פחות", "מעשרה"]) ∧
    (quorum5049 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThingsRequiringTen
