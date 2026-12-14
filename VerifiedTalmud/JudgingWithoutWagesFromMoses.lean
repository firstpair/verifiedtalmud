import VerifiedTalmud.Catalog
/-! 29a:7–8. The first flag marks a wage taken, the second that it was taken for judging. Moses taught for free, so judging for a wage voids the ruling; judging without a wage is valid. The first flag marks that a teacher who teaches for free was found, the second that one is teaching rather than learning. One may pay to learn when no free teacher is found, but one who learned for pay may not charge to teach. -/
namespace Talmud.JudgingWithoutWagesFromMoses
open Catalog

def paragraph7 : List String := ["גמ׳", "מנהני", "מילי", "אמר", "רב", "יהודה", "אמר", "רב", "דאמר", "קרא", "(דברים", "ד,", "ה)", "ראה", "למדתי", "אתכם", "וגו'", "מה", "אני", "בחנם", "אף", "אתם", "בחנם"]
def paragraph8 : List String := ["תניא", "נמי", "הכי", "כאשר", "צוני", "ה'", "אלהי", "מה", "אני", "בחנם", "אף", "אתם", "בחנם", "ומנין", "שאם", "לא", "מצא", "בחנם", "שילמד", "בשכר", "תלמוד", "לומר", "(משלי", "כג,", "כג)", "אמת", "קנה", "ומנין", "שלא", "יאמר", "כשם", "שלמדתיה", "בשכר", "כך", "אלמדנה", "בשכר", "תלמוד", "לומר", "אמת", "קנה", "ואל", "תמכור:"]

def words : List String := paragraph7 ++ paragraph8
abbrev rulingValid (tookWage forJudging : Bool) := !(tookWage && forJudging)
abbrev payAllowed (foundFreeTeacher teaching : Bool) := !foundFreeTeacher && !teaching

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 6).take 4 = ["אמר", "רב", "דאמר", "קרא"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 6 = ["מה", "אני", "בחנם", "אף", "אתם", "בחנם"]) ∧
    (rulingValid true true = false ∧ rulingValid false j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 61).take 3 = ["אמת", "קנה", "ואל"]) ∧
    (payAllowed false false = true ∧ payAllowed f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.JudgingWithoutWagesFromMoses
