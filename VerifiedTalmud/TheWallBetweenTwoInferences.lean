import VerifiedTalmud.Catalog
/-! 16a:7–9. Assume the water reaches produce. Both readings include rinsing the bowl and exclude shielding the wall. Treat the two inferences as rival extensions of the explicit cases. The contradiction is the question being raised. -/
namespace Talmud.TheWallBetweenTwoInferences
open Catalog

def paragraph7 : List String := ["לענין", "הכשר", "זרעים", "תנאי", "היא", "דתנן", "הכופה", "קערה", "על", "הכותל", "בשביל", "שתודח", "הרי", "זה", "בכי", "יותן", "בשביל", "שלא", "ילקה", "הכותל", "אינו", "בכי", "יותן"]
def paragraph8 : List String := ["הא", "גופא", "קשיא", "אמרת", "בשביל", "שתודח", "הרי", "זה", "בכי", "יותן", "הא", "בשביל", "שיודח", "הכותל", "אין", "זה", "בכי", "יותן"]
def paragraph9 : List String := ["והדר", "תני", "בשביל", "שלא", "ילקה", "הכותל", "אינו", "בכי", "יותן", "הא", "בשביל", "שיודח", "הכותל", "ה\"ז", "בכי", "יותן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
inductive Aim where | bowl | wall | protect deriving DecidableEq
abbrev fromFirst (a : Aim) := decide (a = .bowl)
abbrev fromLast (a : Aim) := decide (a ≠ .protect)

theorem textualCase  :
    ((words.drop 10).take 6 = ["בשביל", "שתודח", "הרי", "זה", "בכי", "יותן"] ∧
     (words.drop 16).take 7 = ["בשביל", "שלא", "ילקה", "הכותל", "אינו", "בכי", "יותן"]) ∧
    (fromFirst .bowl = true ∧ fromLast .bowl = true ∧ fromFirst .protect = false ∧ fromLast .protect = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Aim) :
    ((words.drop 33).take 8 = ["הא", "בשביל", "שיודח", "הכותל", "אין", "זה", "בכי", "יותן"] ∧
     (words.drop 50).take 7 = ["הא", "בשביל", "שיודח", "הכותל", "ה\"ז", "בכי", "יותן"]) ∧
    (fromFirst a ≠ fromLast a ↔ a = .wall) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheWallBetweenTwoInferences
