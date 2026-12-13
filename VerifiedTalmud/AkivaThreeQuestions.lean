import VerifiedTalmud.Catalog
/-! 34a:4–5. The refrain occurs once after each topic in the visit to Ginzak. The school’s answers follow the third marker. After the last refrain, prayer on a fast precedes the twelve-month rule for jars, which precedes the white garment. -/
namespace Talmud.AkivaThreeQuestions
open Catalog

def paragraph4 : List String := ["ר\"ע", "איקלע", "לגינזק", "בעו", "מיניה", "מתענין", "לשעות", "או", "אין", "מתענין", "לשעות", "לא", "הוה", "בידיה", "קנקנים", "של", "עובדי", "כוכבים", "אסורין", "או", "מותרין", "לא", "הוה", "בידיה", "במה", "שימש", "משה", "כל", "שבעת", "ימי", "המלואים", "לא", "הוה", "בידיה"]
def paragraph5 : List String := ["אתא", "שאל", "בי", "מדרשא", "אמרי", "הלכתא", "מתענין", "לשעות", "ואם", "השלים", "מתפלל", "תפלת", "תענית", "והלכתא", "קנקנים", "של", "עובדי", "כוכבים", "לאחר", "י\"ב", "חדש", "מותרין", "במה", "שימש", "משה", "שבעת", "ימי", "המלואים", "בחלוק", "לבן", "רב", "כהנא", "מתני", "בחלוק", "לבן", "שאין", "בו", "אימרא:"]

def words : List String := paragraph4 ++ paragraph5
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 11).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ר\"ע"]) else
  if p = «moses» then decide ((words.drop 26).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «moses» = true ∧
     (words.drop 5).take 2 = ["מתענין", "לשעות"] ∧
     (words.drop 14).take 4 = ["קנקנים", "של", "עובדי", "כוכבים"] ∧
     (words.drop 24).take 3 = ["במה", "שימש", "משה"]) ∧
    (hits.length = 3 ∧ 5 < hits.headD 0 ∧ hits.headD 0 < 14 ∧ 14 < hits[1]?.getD 0 ∧ hits[1]?.getD 0 < 24 ∧ 24 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «moses» = true ∧
     (words.drop 34).take 4 = ["אתא", "שאל", "בי", "מדרשא"] ∧
     (words.drop 45).take 2 = ["תפלת", "תענית"] ∧
     (words.drop 52).take 3 = ["לאחר", "י\"ב", "חדש"] ∧
     (words.drop 62).take 2 = ["בחלוק", "לבן"]) ∧
    (hits.getLast?.getD 0 < 34 ∧ 34 < 45 ∧ 45 < 52 ∧ 52 < 62) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaThreeQuestions
