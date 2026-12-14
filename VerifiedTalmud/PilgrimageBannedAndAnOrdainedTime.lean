import VerifiedTalmud.Catalog
/-! 102a:3–5. Penalty 1 is transgressing a positive command, 2 the sword. The first flag says Jeroboam’s decree applies, the second that the person goes up for the festival. God made staying home a transgression; Jeroboam made going up a capital offence. The word et marks an ordained time: for calamity (2), as when Jeroboam left Jerusalem and Ahijah the Shilonite met him, or for good (1), as in “in a favourable time”. The first flag says the context is favourable, the second that the verse uses et. -/
namespace Talmud.PilgrimageBannedAndAnOrdainedTime
open Catalog

def paragraph3 : List String := ["דכתיב", "(הושע", "ה,", "ב)", "ושחטה", "שטים", "העמיקו", "ואני", "מוסר", "לכולם", "אמר", "רבי", "יוחנן", "אמר", "הקב\"ה", "הם", "העמיקו", "משלי", "אני", "אמרתי", "כל", "שאינו", "עולה", "לרגל", "עובר", "בעשה", "והם", "אמרו", "כל", "העולה", "לרגל", "ידקר", "בחרב"]
def paragraph4 : List String := ["(מלכים", "א", "יא,", "כט)", "ויהי", "בעת", "ההיא", "וירבעם", "יצא", "מירושלם", "וימצא", "אותו", "אחיה", "השילוני", "הנביא", "בדרך", "והוא", "מתכסה", "בשלמה", "חדשה", "תנא", "משום", "רבי", "יוסי", "עת", "היא", "מזומנת", "לפורענות"]
def paragraph5 : List String := ["(ירמיהו", "נא,", "יח)", "בעת", "פקודתם", "יאבדו", "תנא", "משום", "רבי", "יוסי", "עת", "מזומנת", "לפורענות", "(ישעיהו", "מט,", "ח)", "בעת", "רצון", "עניתיך", "תנא", "משום", "ר'", "יוסי", "עת", "מזומנת", "לטובה", "(שמות", "לב,", "לד)", "וביום", "פקדי", "ופקדתי", "עליהם", "חטאתם", "תנא", "משום", "רבי", "יוסי", "עת", "היא", "מזומנת", "לפורענות", "(בראשית", "לח,", "א)", "ויהי", "בעת", "ההיא", "וירד", "יהודה", "מאת", "אחיו", "תנא", "משום", "ר'", "יוסי", "עת", "מזומנת", "לפורענות"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev penalty (jeroboamsDecree goesUp : Bool) : Nat := if jeroboamsDecree then (if goesUp then 2 else 0) else (if goesUp then 0 else 1)
abbrev ordained (favourable sameWord : Bool) : Nat := if sameWord then (if favourable then 1 else 2) else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 4 = ["אמר", "רבי", "יוחנן", "אמר"]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 40).take 3 = ["וירבעם", "יצא", "מירושלם"]) else
  if p = «ahijah-the-shilonite» then decide ((words.drop 45).take 3 = ["אחיה", "השילוני", "הנביא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 53).take 6 = ["תנא", "משום", "רבי", "יוסי", "עת", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «ahijah-the-shilonite» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 5 = ["כל", "העולה", "לרגל", "ידקר", "בחרב"]) ∧
    (penalty false false = 1 ∧ penalty true true = 2 ∧ penalty true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «ahijah-the-shilonite» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 84).take 3 = ["עת", "מזומנת", "לטובה"]) ∧
    (ordained true true = 1 ∧ ordained false true = 2 ∧ ordained true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PilgrimageBannedAndAnOrdainedTime
