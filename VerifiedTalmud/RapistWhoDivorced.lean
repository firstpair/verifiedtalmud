import VerifiedTalmud.Catalog
/-! 5a:4–6. The first flag marks a priest, who may not remarry her, the second the duty to remarry her; an Israelite remarries and is not flogged, while a priest is flogged and does not remarry. “All his days” turns the prohibition into one rectified by a positive duty; the first flag marks a bare prohibition, the second that it is rectified by remarriage, and one is flogged only for a bare one. -/
namespace Talmud.RapistWhoDivorced
open Catalog

def paragraph4 : List String := ["לישנא", "אחרינא", "מיתיבי", "אונס", "שגירש", "אם", "ישראל", "הוא", "מחזיר", "ואינו", "לוקה", "ואם", "כהן", "הוא", "לוקה", "ואינו", "מחזיר", "קתני", "אם", "ישראל", "הוא", "מחזיר", "תיובתא", "דאביי"]
def paragraph5 : List String := ["שאני", "התם", "דרחמנא", "אמר", "כל", "ימיו", "כל", "ימיו", "בעמוד", "והחזיר"]
def paragraph6 : List String := ["ורבא", "אמר", "לך", "אי", "לא", "כתב", "רחמנא", "כל", "ימיו", "הוה", "אמינא", "לילקי", "וליהדר", "דהוה", "ליה", "לאו", "גרידא", "דכתיב", "לא", "יוכל", "לשלחה", "אהכי", "כתב", "קרא", "כל", "ימיו", "לשווייה", "לאונס", "ללא", "תעשה", "שניתק", "לעשה", "דאין", "לוקין", "עליו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev rapistFlogged (isPriest mustRemarry : Bool) := isPriest || !mustRemarry
abbrev floggedForLav (lavOnly rectifiedByPositive : Bool) := lavOnly && !rectifiedByPositive

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 22).take 2 = ["תיובתא", "דאביי"]) else
  if p = «rava» then decide ((words.drop 34).take 3 = ["ורבא", "אמר", "לך"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["אם", "ישראל", "הוא", "מחזיר", "ואינו", "לוקה"]) ∧
    (rapistFlogged false true = false ∧ rapistFlogged true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 60).take 6 = ["לשווייה", "לאונס", "ללא", "תעשה", "שניתק", "לעשה"]) ∧
    (floggedForLav true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RapistWhoDivorced
