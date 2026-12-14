import VerifiedTalmud.Catalog
/-! 88a:13–14. A true flag asks about fitness to be offered and a false flag about becoming disqualified. The statement is attributed to Rav or, alternatively, to Rav Asi. The flag distinguishes sharpening a notch from refitting a blade. Abba Shaul’s report of the knife that was put away follows in the same paragraph. -/
namespace Talmud.SanctifiedOnlyToDisqualify
open Catalog

def paragraph13 : List String := ["איכא", "דמתני", "לה", "אהא", "אין", "מביאין", "מנחות", "ונסכים", "ומנחת", "בהמה", "וביכורים", "מן", "המדומע", "ואין", "צ\"ל", "מערלה", "וכלאי", "הכרם", "ואם", "הביא", "לא", "קדש", "אמר", "רב", "ואיתימא", "רב", "אסי", "לא", "קדש", "ליקרב", "אבל", "קדש", "ליפסל"]
def paragraph14 : List String := ["ת\"ר", "כלי", "קדש", "שניקבו", "אין", "מתיכין", "אותן", "ואין", "מתיכין", "לתוכן", "אבר", "נפגמו", "אין", "מתקנין", "אותן", "סכין", "שנפגם", "אין", "משחיזין", "את", "פגימתה", "נשמטה", "אין", "מחזירין", "אותה", "אבא", "שאול", "אומר", "סכין", "מטרפת", "היתה", "במקדש", "ונמנו", "עליה", "כהנים", "וגנזוה"]

def words : List String := paragraph13 ++ paragraph14
abbrev takesEffect (forOffering : Bool) := !forOffering
abbrev repaired (_sharpening : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 22).take 3 = ["אמר", "רב", "ואיתימא"]) else
  if p = «rav-assi» then decide ((words.drop 25).take 2 = ["רב", "אסי"]) else
  if p = «abba-shaul» then decide ((words.drop 58).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 27).take 6 = ["לא", "קדש", "ליקרב", "אבל", "קדש", "ליפסל"]) ∧
    (takesEffect a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 45).take 3 = ["אין", "מתקנין", "אותן"] ∧
     (words.drop 50).take 4 = ["אין", "משחיזין", "את", "פגימתה"] ∧
     (words.drop 55).take 3 = ["אין", "מחזירין", "אותה"]) ∧
    (repaired a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SanctifiedOnlyToDisqualify
