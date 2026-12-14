import VerifiedTalmud.Catalog
/-! 30a:11–17. Rabbi Yoḥanan writes only the outcome. Reish Lakish lists who acquitted and who convicted. The third wording is left out because its attribution is bracketed. Code the concern about talebearing as one and the concern about the appearance of falsehood as two. -/
namespace Talmud.VerdictWording
open Catalog

def paragraph11 : List String := ["ר'", "יוחנן", "אמר", "זכאי", "ריש", "לקיש", "אמר", "פלוני", "ופלוני", "מזכין", "(ופלוני", "ופלוני", "מחייבין)", "רבי", "(אליעזר)", "אמר", "מדבריהן", "נזדכה", "פלוני"]
def paragraph12 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "לשלומי", "איהו", "מנתא", "בהדייהו", "דלמאן", "דאמר", "זכאי", "משלם", "ולמאן", "דאמר", "פלוני", "ופלוני", "מזכין", "ופלוני", "ופלוני", "מחייבין", "לא", "משלם"]
def paragraph13 : List String := ["ולמ\"ד", "זכאי", "משלם", "לימא", "להו", "אי", "לדידי", "צייתיתון", "אתון", "נמי", "לא", "שלמיתון"]
def paragraph14 : List String := ["אלא", "איכא", "בינייהו", "לשלומי", "אינהו", "מנתא", "דידיה", "למ\"ד", "זכאי", "משלמי", "למ\"ד", "פלוני", "ופלוני", "מזכין", "ופלוני", "ופלוני", "מחייבין", "לא", "משלמי"]
def paragraph15 : List String := ["ולמאן", "דאמר", "זכאי", "משלמי", "ולימרו", "ליה", "אי", "לאו", "את", "בהדן", "לא", "הוה", "סליק", "דינא", "מידי"]
def paragraph16 : List String := ["אלא", "איכא", "בינייהו", "משום", "(ויקרא", "יט,", "טז)", "לא", "תלך", "רכיל", "בעמך", "רבי", "יוחנן", "אמר", "זכאי", "משום", "לא", "תלך", "רכיל"]
def paragraph17 : List String := ["ריש", "לקיש", "אמר", "פלוני", "ופלוני", "מזכין", "ופלוני", "פלוני", "מחייבין", "משום", "דמיחזי", "כשיקרא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev namesJudges (p : Person) : Bool := if p = «rabbi-shimon-b-lakish» then true else false
abbrev reason (p : Person) : Nat := if p = «rabbi-yochanan-b-napacha» then 1 else if p = «rabbi-shimon-b-lakish» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["יוחנן", "אמר", "זכאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 4 = ["ריש", "לקיש", "אמר", "פלוני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 9 = ["יוחנן", "אמר", "זכאי", "ריש", "לקיש", "אמר", "פלוני", "ופלוני", "מזכין"]) ∧
    (namesJudges «rabbi-yochanan-b-napacha» = false ∧ namesJudges «rabbi-shimon-b-lakish» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 98).take 8 = ["רבי", "יוחנן", "אמר", "זכאי", "משום", "לא", "תלך", "רכיל"] ∧
     (words.drop 115).take 3 = ["משום", "דמיחזי", "כשיקרא"]) ∧
    (reason «rabbi-yochanan-b-napacha» ≠ reason «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VerdictWording
