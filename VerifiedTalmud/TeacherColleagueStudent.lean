import VerifiedTalmud.Catalog
/-! 106b:22. Count one each for teacher, colleague and student. Code teacher as 3, colleague as 2 and student as 1. The verse quoted is the first stage, where David calls him his master. -/
namespace Talmud.TeacherColleagueStudent
open Catalog

def words : List String := ["וא\"ר", "יוחנן", "בתחלה", "קרא", "דוד", "לאחיתופל", "רבו", "ולבסוף", "קראו", "חבירו", "ולבסוף", "קראו", "תלמידו", "בתחילה", "קראו", "רבו", "(תהלים", "נה,", "יד)", "ואתה", "אנוש", "כערכי", "אלופי", "ומיודעי", "ולבסוף", "קראו", "חבירו", "(תהלים", "נה,", "טו)", "אשר", "יחדו", "נמתיק", "סוד", "בבית", "אלהים", "נהלך", "ברגש", "ולבסוף", "קראו", "תלמידו", "(תהלים", "מא,", "י)", "גם", "איש", "שלומי", "אשר", "בטחתי", "בו"]

abbrev rankGiven (speaker : Person) (stage : Nat) : Nat := if speaker = «king-david» then (if stage = 1 then 3 else if stage = 2 then 2 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «king-david» then decide ((words.drop 4).take 1 = ["דוד"]) else
  if p = «achitofel» then decide ((words.drop 5).take 1 = ["לאחיתופל"]) else
  false

theorem textualCase (r c s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-david» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 2).take 11 = ["בתחלה", "קרא", "דוד", "לאחיתופל", "רבו", "ולבסוף", "קראו", "חבירו", "ולבסוף", "קראו", "תלמידו"]) ∧
    (r = 1 → c = 1 → s = 1 → r + c + s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-david» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 19).take 5 = ["ואתה", "אנוש", "כערכי", "אלופי", "ומיודעי"]) ∧
    (rankGiven «king-david» 1 = 3 ∧ rankGiven «king-david» 1 > rankGiven «king-david» 2 ∧ rankGiven «king-david» 2 > rankGiven «king-david» 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeacherColleagueStudent
