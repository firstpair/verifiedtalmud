import VerifiedTalmud.Catalog
/-! 28a:2–4. The flag marks that the courtyard is hers. She moves away, unless the courtyard is hers, in which case he moves. Hardship 2 is greater than 1. Rav says wandering is harder for a man than for a woman, which bears on the courtyard they share. -/
namespace Talmud.WhoMovesAwayFromWhom
open Catalog

def paragraph2 : List String := ["מי", "נדחה", "מפני", "מי", "ת\"ש", "דתניא", "היא", "נדחית", "מפניו", "ואין", "הוא", "נדחה", "מפניה", "ואם", "היתה", "חצר", "שלה", "הוא", "נדחה", "מפניה"]
def paragraph3 : List String := ["איבעיא", "להו", "היתה", "חצר", "של", "שניהם", "מהו", "ת\"ש", "היא", "נדחית", "מפניו", "במאי", "עסקינן", "אילימא", "בחצר", "שלו", "פשיטא", "ואלא", "בחצר", "שלה", "והתניא", "אם", "היתה", "חצר", "שלה", "הוא", "נדחה", "מפניה", "אלא", "לאו", "כי", "האי", "גוונא", "דלמא", "דאגיר", "מיגר"]
def paragraph4 : List String := ["מאי", "הוי", "עלה", "ת\"ש", "(ישעיהו", "כב,", "יז)", "הנה", "ה'", "מטלטלך", "טלטלה", "גבר", "ואמר", "רב", "טלטולי", "דגברא", "קשין", "מדאיתתא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev sheMoves (herCourtyard : Bool) : Bool := !herCourtyard
abbrev hardship (isMan : Bool) : Nat := if isMan then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 69).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 6).take 7 = ["היא", "נדחית", "מפניו", "ואין", "הוא", "נדחה", "מפניה"]) ∧
    (sheMoves false = true ∧ sheMoves true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 70).take 4 = ["טלטולי", "דגברא", "קשין", "מדאיתתא"]) ∧
    (hardship false < hardship true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoMovesAwayFromWhom
