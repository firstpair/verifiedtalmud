import VerifiedTalmud.Catalog
/-! 27a:20–21. For the first meal compare ordinary baskets with the three excluded containers. During intermediate days, track the blessing and the line of consolers separately. The meal test assumes the ordinary basket is the only alternative offered. The last coordinate tests whether these clauses allow setting the bier down in the street. The festival restriction discourages eulogies. The independent dignity restriction for women continues on ordinary days. -/
namespace Talmud.ConsolationAndTheStreetDuringTheFestival
open Catalog

def paragraph20 : List String := ["מתני׳", "אין", "מוליכין", "לבית", "האבל", "לא", "בטבלא", "ולא", "באסקוטלא", "ולא", "בקנון", "אלא", "בסלים", "ואין", "אומרים", "ברכת", "אבלים", "במועד", "אבל", "עומדין", "בשורה", "ומנחמין", "ופוטרין", "את", "הרבים"]
def paragraph21 : List String := ["אין", "מניחין", "את", "המטה", "ברחוב", "שלא", "להרגיל", "את", "ההספד", "ולא", "של", "נשים", "לעולם", "מפני", "הכבוד:"]

def words : List String := paragraph20 ++ paragraph21
abbrev gathering1478 (festival woman : Bool) := (!festival,true,!(festival || woman))
abbrev meal1478 (basket : Bool) := basket

theorem textualCase (b w : Bool) :
    ((words.drop 11).take 14 = ["אלא", "בסלים", "ואין", "אומרים", "ברכת", "אבלים", "במועד", "אבל", "עומדין", "בשורה", "ומנחמין", "ופוטרין", "את", "הרבים"]) ∧
    ((meal1478 b = true ∧ (gathering1478 true w).1 = false ∧ (gathering1478 true w).2.1 = true) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 25).take 15 = ["אין", "מניחין", "את", "המטה", "ברחוב", "שלא", "להרגיל", "את", "ההספד", "ולא", "של", "נשים", "לעולם", "מפני", "הכבוד:"]) ∧
    ((gathering1478 false w).2.2 ≠ (gathering1478 true w).2.2 ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ConsolationAndTheStreetDuringTheFestival
