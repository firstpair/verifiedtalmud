import VerifiedTalmud.Catalog
/-! 32a:10. Roof means the houses themselves supply the wall. Ancient means the wall dates from Joshua’s era. Count only courtyards with at least two houses. Assume the qualifying courtyards do not share houses. Two per courtyard gives a lower bound on the total. -/
namespace Talmud.CourtyardsAndTheWallFromJoshua
open Catalog

def words : List String := ["מתני׳", "עיר", "שגגותיה", "חומתה", "ושאינה", "מוקפת", "חומה", "מימות", "יהושע", "בן", "נון", "אינה", "כבתי", "ערי", "חומה", "ואלו", "הן", "בתי", "ערי", "חומה", "שלש", "חצרות", "של", "שני", "בתים", "מוקפת", "חומה", "מימות", "יהושע", "בן", "נון", "כגון", "קצרה", "הישנה", "של", "ציפורי", "וחקרה", "של", "גוש", "חלב", "ויודפת", "הישנה", "וגמלא", "וגדוד", "וחדיד", "ואונה", "וירושלים", "וכן", "כיוצא", "בהן:"]

abbrev qualifies (roof ancient : Bool) (courts : Nat) := roof = false ∧ ancient = true ∧ 3 ≤ courts

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 8).take 3 = ["יהושע", "בן", "נון"]) else
  false

theorem textualCase (a r : Bool) (n : Nat) :
    (inPassage «joshua» = true ∧
     (words.drop 1).take 14 = ["עיר", "שגגותיה", "חומתה", "ושאינה", "מוקפת", "חומה", "מימות", "יהושע", "בן", "נון", "אינה", "כבתי", "ערי", "חומה"]) ∧
    (¬ qualifies true a n ∧ ¬ qualifies r false n) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies]

theorem consequence (c houses : Nat) :
    (inPassage «joshua» = true ∧
     (words.drop 20).take 11 = ["שלש", "חצרות", "של", "שני", "בתים", "מוקפת", "חומה", "מימות", "יהושע", "בן", "נון"]) ∧
    (qualifies false true c → 2*c ≤ houses → 6 ≤ houses) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies]; omega

end Talmud.CourtyardsAndTheWallFromJoshua
