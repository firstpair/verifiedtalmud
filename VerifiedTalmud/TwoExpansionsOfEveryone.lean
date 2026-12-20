import VerifiedTalmud.Catalog
/-! 3a:16, 3a:17. SOURCE. Index the two occurrences in the order of the answer. They add distinct subjects, a Samaritan and an apostate Israelite. The qualifications of their acts are outside this comparison. DISPUTE. The response on 3b depends on whether the text already names slaves explicitly. If so, it extends to a move to a worse residence. -/
namespace Talmud.TwoExpansionsOfEveryone
open Catalog

def paragraph16 : List String := ["הכל", "שוחטין", "לאתויי", "מאי", "חדא", "לאתויי", "כותי", "וחדא", "לאתויי", "ישראל", "מומר"]
def paragraph17 : List String := ["הכל", "מעלין", "לא\"י", "לאתויי", "מאי"]
def context3bp1 : List String := ["לאתויי", "עבדים", "ולמאן", "דתני", "עבדים", "בהדיא", "לאתויי", "מאי", "לאתויי", "מנוה", "היפה", "לנוה", "הרעה"]
def words : List String := paragraph16 ++ paragraph17

inductive Addition where | samaritan | apostate | servants | worseHome
  deriving DecidableEq
def slaughter (later : Bool) := if later then Addition.apostate else Addition.samaritan
def ascent (servantsExplicit : Bool) := if servantsExplicit then Addition.worseHome else Addition.servants

theorem slaughterers (second : Bool) :
    ((words.drop 0).take 4 = ["הכל", "שוחטין", "לאתויי", "מאי"] ∧
     (words.drop 4).take 7 = ["חדא", "לאתויי", "כותי", "וחדא", "לאתויי", "ישראל", "מומר"]) ∧
    (slaughter second ≠ slaughter (!second)) := by
  refine ⟨by decide, ?_⟩
  cases second <;> decide

theorem readingForAscent (stated : Bool) :
    ((context3bp1.drop 0).take 2 = ["לאתויי", "עבדים"] ∧
     (context3bp1.drop 8).take 5 = ["לאתויי", "מנוה", "היפה", "לנוה", "הרעה"] ∧
     (words.drop 11).take 5 = ["הכל", "מעלין", "לא\"י", "לאתויי", "מאי"]) ∧
    ((ascent stated = .worseHome ↔ stated = true) ∧ ascent false = .servants) := by
  refine ⟨by decide, ?_⟩
  cases stated <;> decide

end Talmud.TwoExpansionsOfEveryone
