import VerifiedTalmud.Catalog
/-! 63a:15–16. The flags record issuing a ruling and doing so in the teacher’s presence. The surrounding discussion asks whether absence changes the matter. Count completed months of that year at the time of death. A death before the year ended leaves at most eleven. -/
namespace Talmud.RulingInMosesPresence
open Catalog

def paragraph15 : List String := ["ושלא", "בפניו", "לא", "והא", "תניא", "ר\"א", "אומר", "לא", "מתו", "בני", "אהרן", "עד", "שהורו", "הלכה", "בפני", "משה", "רבן", "מאי", "דרוש", "(ויקרא", "א,", "ז)", "ונתנו", "בני", "אהרן", "הכהן", "אש", "על", "המזבח", "אמרו", "אף", "על", "פי", "שהאש", "יורדת", "מן", "השמים", "מצוה", "להביא", "מן", "ההדיוט"]
def paragraph16 : List String := ["ותלמיד", "אחד", "היה", "לו", "לרבי", "אליעזר", "שהורה", "הלכה", "בפניו", "אמר", "רבי", "אליעזר", "לאימא", "שלום", "אשתו", "תמיה", "אני", "אם", "יוציא", "זה", "שנתו", "ולא", "הוציא", "שנתו"]

def words : List String := paragraph15 ++ paragraph16
abbrev culpable (ruled present : Bool) := ruled && present

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 10).take 1 = ["אהרן"]) else
  if p = «moses» then decide ((words.drop 15).take 1 = ["משה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 45).take 2 = ["לרבי", "אליעזר"]) else
  if p = «ema-shalom» then decide ((words.drop 53).take 2 = ["לאימא", "שלום"]) else
  false

theorem textualCase (r p : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «ema-shalom» = true ∧
     (words.drop 7).take 10 = ["לא", "מתו", "בני", "אהרן", "עד", "שהורו", "הלכה", "בפני", "משה", "רבן"]) ∧
    (culpable r p = true ↔ r = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence (m : Nat) :
    (inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «ema-shalom» = true ∧
     (words.drop 56).take 6 = ["תמיה", "אני", "אם", "יוציא", "זה", "שנתו"] ∧
     (words.drop 62).take 3 = ["ולא", "הוציא", "שנתו"]) ∧
    (m < 12 → m + 1 ≤ 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RulingInMosesPresence
