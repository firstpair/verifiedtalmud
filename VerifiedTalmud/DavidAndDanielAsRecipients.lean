import VerifiedTalmud.Catalog
/-! 15a:17. Read the words before and after the shared verb. The first recipient is paired with Araunah and the second with Darius. Flatten the two three-word clauses and remove the common verb. Exactly four distinct names remain, so no speaker or recipient is repeated in these clauses. -/
namespace Talmud.DavidAndDanielAsRecipients
open Catalog

def words : List String := ["ואמר", "רבי", "אלעזר", "אמר", "ר'", "חנינא", "לעולם", "אל", "תהי", "ברכת", "הדיוט", "קלה", "בעיניך", "שהרי", "שני", "גדולי", "הדור", "ברכום", "שני", "הדיוטות", "ונתקיימה", "בהן", "ואלו", "הן", "דוד", "ודניאל", "דוד", "דברכיה", "ארונה", "דכתיב", "(שמואל", "ב", "כד,", "כג)", "ויאמר", "ארונה", "אל", "המלך", "וגו'", "דניאל", "דברכיה", "דריוש", "דכתיב", "(דניאל", "ו,", "יז)", "אלהך", "די", "אנת", "פלח", "ליה", "בתדירא", "הוא", "ישיזבינך"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def blessings := [(words.drop 26).take 3, (words.drop 39).take 3].map (fun row => row.map letters)

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 24).take 1 = ["דוד"]) else
  if p = «daniel» then decide ((words.drop 39).take 1 = ["דניאל"]) else
  if p = «araunah» then decide ((words.drop 28).take 1 = ["ארונה"]) else
  if p = «darius» then decide ((words.drop 41).take 1 = ["דריוש"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «daniel» = true ∧
     inPassage «araunah» = true ∧
     inPassage «darius» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 4 = ["שהרי", "שני", "גדולי", "הדור"] ∧
     (words.drop 26).take 3 = ["דוד", "דברכיה", "ארונה"] ∧
     (words.drop 39).take 3 = ["דניאל", "דברכיה", "דריוש"]) ∧
    (blessings.map (fun row => (row.headD [],row.getLast?.getD [])) = [("דוד".toList,"ארונה".toList),("דניאל".toList,"דריוש".toList)]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «daniel» = true ∧
     inPassage «araunah» = true ∧
     inPassage «darius» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 3 = ["ברכום", "שני", "הדיוטות"] ∧
     (words.drop 20).take 2 = ["ונתקיימה", "בהן"] ∧
     (words.drop 22).take 4 = ["ואלו", "הן", "דוד", "ודניאל"]) ∧
    ((blessings.flatten.filter (· != "דברכיה".toList)).eraseDups.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidAndDanielAsRecipients
