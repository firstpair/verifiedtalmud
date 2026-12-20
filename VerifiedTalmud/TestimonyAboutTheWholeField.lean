import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.InspectionDuringLaundering
/-! 57a:12–13, 57a:14–15, 57a:16. Keep the preceding issue of a plowed field reported by Rav Yehuda bar Ami in Rav Yehuda’s name separate from testimony about the location of a specific grave. Assume the conduct test is met. The additional evidence affects only the latter subject. Represent the distinct area traversed in units. With all of the stated field covered, the additional requirement fails exactly for a positive extra strip. The teaching does not impose that speculative extension. Apply the earlier topic-specific rule to each new example, travel limits and wine. A disqualification on one subject alone does not imply a disqualification on the other. -/
namespace Talmud.TestimonyAboutTheWholeField
open Catalog

def paragraph12 : List String := ["ולא", "מהימני", "והתניא", "שדה", "שאבד", "בה", "קבר", "נאמן", "כותי", "לומר", "אין", "שם", "קבר"]
def paragraph13 : List String := ["לפי", "שאינו", "מעיד", "אלא", "על", "גופו", "של", "קבר", "אילן", "שהוא", "מיסך", "על", "הארץ", "נאמן", "לומר", "אין", "תחתיו", "קבר", "לפי", "שאינו", "מעיד", "אלא", "על", "גופו", "של", "קבר"]
def paragraph14 : List String := ["א\"ר", "יוחנן", "במהלך", "ובא", "על", "פני", "כולה"]
def paragraph15 : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "רצועה", "נפקא", "קמ\"ל"]
def paragraph16 : List String := ["זה", "הכלל", "כו'", "זה", "הכלל", "לאתויי", "מאי", "לאתויי", "תחומין", "ויין", "נסך"]
def context57ap11 : List String := ["רב", "יהודה", "בר", "אמי", "משמיה", "דרב", "יהודה", "אמר", "בית", "הפרס", "שנידש", "טהור", "ותנא", "החורש", "בית", "הקברות", "הרי", "זה", "עושה", "בית", "הפרס", "ועד", "כמה", "הוא", "עושה", "מלא", "מענה", "מאה", "אמה", "בית", "ארבעת", "סאין", "רבי", "יוסי", "אומר", "חמש"]
def context56bp24 : List String := ["ואין", "נאמנין", "לא", "על", "הסככות", "ולא", "על", "הפרעות", "ולא", "על", "בית", "הפרס"]
def context56bp25 : List String := ["זה", "הכלל", "דבר", "שחשודים", "בו", "אין", "נאמנין", "עליו", "גמ׳"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

open InspectionDuringLaundering
def supported (grave whole suspect : Bool) := grave && whole && !suspect
def coversGround (walked area extraStrip : Nat) : Prop := area + extraStrip ≤ walked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 2 = ["יוחנן", "במהלך"]) else
  if p = «rabbi-yehudah-b-ami» then decide ((context57ap11.drop 0).take 4 = ["רב", "יהודה", "בר", "אמי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context57ap11.drop 4).take 3 = ["משמיה", "דרב", "יהודה"]) else
  false

theorem subject (s : Bool) :
    (inPassage «rabbi-yehudah-b-ami» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context56bp24.drop 0).take 12 = ["ואין", "נאמנין", "לא", "על", "הסככות", "ולא", "על", "הפרעות", "ולא", "על", "בית", "הפרס"] ∧
     (words.drop 3).take 10 = ["שדה", "שאבד", "בה", "קבר", "נאמן", "כותי", "לומר", "אין", "שם", "קבר"] ∧
     (words.drop 13).take 8 = ["לפי", "שאינו", "מעיד", "אלא", "על", "גופו", "של", "קבר"]) ∧
    (supported true true s ≠ supported false true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem strip (n x : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 5 = ["במהלך", "ובא", "על", "פני", "כולה"] ∧
     (words.drop 50).take 5 = ["מהו", "דתימא", "רצועה", "נפקא", "קמ\"ל"]) ∧
    (coversGround n n 0 ∧ (¬ coversGround n n x ↔ 0 < x)) := by
  refine ⟨by decide, ?_⟩
  unfold coversGround
  omega

theorem otherTopics (a b : Bool) :
    ((context56bp25.drop 2).take 6 = ["דבר", "שחשודים", "בו", "אין", "נאמנין", "עליו"] ∧
     (words.drop 62).take 4 = ["לאתויי", "תחומין", "ויין", "נסך"]) ∧
    (trusted true a ≠ trusted true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TestimonyAboutTheWholeField
