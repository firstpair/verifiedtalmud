import VerifiedTalmud.Catalog
/-! 56b:7–8. On Rabbi Meir’s reading the shearing and labor restrictions survive, while this prohibition on causing a blemish no longer applies. Within the protected class the prohibition reaches indirect causation even in the absence of a direct act. -/
namespace Talmud.TwoReadingsOfTheBlemishVerse
open Catalog

def paragraph7 : List String := ["אלא", "למעוטי", "פסולי", "המוקדשים", "לאחר", "פדיונם", "סלקא", "דעתך", "אמינא", "הואיל", "ואסירי", "בגיזה", "ועבודה", "במומם", "נמי", "ליתסרי", "קמ\"ל"]
def paragraph8 : List String := ["ורבנן", "נמי", "הכתיב", "(ויקרא", "כב,", "כא)", "כל", "מום", "לא", "יהיה", "בו", "ההוא", "מיבעי", "ליה", "לכדתניא", "וכל", "מום", "לא", "יהיה", "בו", "אין", "לי", "אלא", "שלא", "יהא", "בו", "מום", "מנין", "שלא", "יגרום", "לו", "ע\"י", "אחרים", "שלא", "יניח", "בצק", "או", "דבילה", "על", "גבי", "האוזן", "כדי", "שיבא", "הכלב", "ויטלנו", "ת\"ל", "כל", "מום", "אמר", "מום", "ואמר", "כל", "מום"]

def words : List String := paragraph7 ++ paragraph8
abbrev restrictions262 (redeemed : Bool) := (true, !redeemed)
abbrev cause262 (direct indirect : Bool) := direct || indirect

theorem textualCase  :
    ((words.drop 1).take 5 = ["למעוטי", "פסולי", "המוקדשים", "לאחר", "פדיונם"] ∧
     (words.drop 9).take 8 = ["הואיל", "ואסירי", "בגיזה", "ועבודה", "במומם", "נמי", "ליתסרי", "קמ\"ל"]) ∧
    (restrictions262 true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 17).take 3 = ["ורבנן", "נמי", "הכתיב"] ∧
     (words.drop 44).take 6 = ["מנין", "שלא", "יגרום", "לו", "ע\"י", "אחרים"] ∧
     (words.drop 65).take 5 = ["אמר", "מום", "ואמר", "כל", "מום"]) ∧
    (cause262 false i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoReadingsOfTheBlemishVerse
