import VerifiedTalmud.Catalog
/-! 125a:1–2. In both collections the specific asset was absent from the estate. Allow independent sale flags for the two assets. Treat another party’s power of disposal as defeating the possession test even if the asset has been identified. This is the argument under examination. -/
namespace Talmud.CollectedLandAndThePowerOfPriorSale
open Catalog

def paragraph1 : List String := ["מאי", "שנא", "מעות", "דלא", "דלאו", "הני", "מעות", "שבק", "אבוהון", "קרקע", "נמי", "לאו", "הא", "קרקע", "שבק", "אבוהון"]
def paragraph2 : List String := ["ועוד", "(הא", "את", "הוא", "דאמרת)", "מסתבר", "טעמא", "דבני", "מערבא", "דאי", "קדים", "סבתא", "וזבנא", "זבינה", "זביני"]

def words : List String := paragraph1 ++ paragraph2
abbrev passesTest (leftByFather alienableByOther : Bool) := leftByFather && !alienableByOther

theorem textualCase (cash land : Bool) :
    ((words.drop 4).take 5 = ["דלאו", "הני", "מעות", "שבק", "אבוהון"] ∧
     (words.drop 9).take 7 = ["קרקע", "נמי", "לאו", "הא", "קרקע", "שבק", "אבוהון"]) ∧
    (passesTest false cash = passesTest false land ∧ passesTest false land = false) := by
  refine ⟨by decide, ?_⟩
  cases cash <;> cases land <;> decide

theorem consequence (s : Bool) :
    ((words.drop 25).take 6 = ["דאי", "קדים", "סבתא", "וזבנא", "זבינה", "זביני"]) ∧
    (passesTest true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CollectedLandAndThePowerOfPriorSale
