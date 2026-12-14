import VerifiedTalmud.Catalog
/-! 55b:1–2. One gives the rule itself, one admits the sides, and one excludes the sides of the sides. He uses the two remaining verses for the north and for the sides. He needs no verse for the sides of the sides. -/
namespace Talmud.ThreeVersesForTheEntrance
open Catalog

def paragraph1 : List String := ["במאי", "קא", "מיפלגי", "תנא", "קמא", "סבר", "תלתא", "קראי", "כתיבי", "חד", "לגופיה", "דניבעי", "פתח", "אהל", "מועד", "וחד", "להכשיר", "צדדין", "וחד", "לפסול", "צידי", "צדדין", "וצפון", "לא", "איצטריך", "קרא"]
def paragraph2 : List String := ["ור'", "אליעזר", "סבר", "חד", "לגופיה", "דניבעי", "פתח", "אהל", "מועד", "וחד", "להכשיר", "צפון", "וחד", "להכשיר", "צדדין", "וצידי", "צדדין", "לא", "איצטריך", "קרא"]

def words : List String := paragraph1 ++ paragraph2
abbrev fitEliezer (north sides : Bool) := north || sides

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 26).take 3 = ["ור'", "אליעזר", "סבר"]) else
  false

theorem textualCase (r s x : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 16 = ["תלתא", "קראי", "כתיבי", "חד", "לגופיה", "דניבעי", "פתח", "אהל", "מועד", "וחד", "להכשיר", "צדדין", "וחד", "לפסול", "צידי", "צדדין"]) ∧
    (r = 1 → s = 1 → x = 1 → r + s + x = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 35).take 6 = ["וחד", "להכשיר", "צפון", "וחד", "להכשיר", "צדדין"]) ∧
    (fitEliezer n s = false ↔ n = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

end Talmud.ThreeVersesForTheEntrance
