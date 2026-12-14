import VerifiedTalmud.Catalog
/-! 80a:11–12. The second flag marks animals that clear the house of pests. Count dogs, cats, monkeys and martens as one kind each. -/
namespace Talmud.SmallWildAnimalsAndHouseCleaners
open Catalog

def paragraph11 : List String := ["כשם", "שאמרו", "אין", "מגדלין", "בהמה", "דקה", "כך", "אמרו", "אין", "מגדלין", "חיה", "דקה", "ר'", "ישמעאל", "אומר", "מגדלין", "כלבים", "כופרין", "וחתולים", "וקופין", "וחולדות", "סנאים", "מפני", "שעשויים", "לנקר", "את", "הבית"]
def paragraph12 : List String := ["מאי", "חולדות", "סנאים", "אמר", "רב", "יהודה", "שרצא", "חרצא", "ואיכא", "דאמרי", "חרזא", "דקטיני", "שקיה", "ורעיא", "ביני", "וורדיני", "ומאי", "שרצא", "דמתתאי", "שקיה"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayRaise (small cleansHouse : Bool) := !small || cleansHouse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 13).take 3 = ["ישמעאל", "אומר", "מגדלין"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 7 = ["מגדלין", "כלבים", "כופרין", "וחתולים", "וקופין", "וחולדות", "סנאים"]) ∧
    (mayRaise true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 27).take 6 = ["מאי", "חולדות", "סנאים", "אמר", "רב", "יהודה"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SmallWildAnimalsAndHouseCleaners
