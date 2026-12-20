import VerifiedTalmud.Catalog
/-! 18b:12, 18b:16. Use the hypothetical namesakes Yosef ben Shimon. Treat the courthouse as busy. Rabba takes the document to have been found there, whereas Rabbi Zeira allows discovery outside. Compare the long-delay conditions only. Rabbi Yirmeya’s solution uses the witnesses’ account of what they signed. To posit a different matching document would require the parties’ names and the witnesses’ names to coincide. The reply declines to require that further exclusion. -/
namespace Talmud.TwoNamesAndTheWitnessPair
open Catalog

def paragraph12 : List String := ["למ\"ד", "לר'", "זירא", "במקום", "שהשיירות", "מצויות", "ואע\"ג", "שלא", "הוחזקו", "שני", "יוסף", "בן", "שמעון", "ופליגא", "דרבה", "במאי", "קא", "מיפלגי"]
def paragraph16 : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "ליחוש", "דלמא", "אתרמי", "שמא", "כשמא", "ועדים", "כעדים", "קא", "משמע", "לן"]
def context18bp15 : List String := ["ר'", "ירמיה", "אמר", "כגון", "דקא", "אמרי", "עדים", "מעולם", "לא", "חתמנו", "אלא", "על", "גט", "אחד", "של", "יוסף", "בן", "שמעון"]
def context18bp13 : List String := ["רבה", "סבר", "דקתני", "כל", "מעשה", "ב\"ד", "הרי", "זה", "יחזיר", "דאשתכח", "בב\"ד", "עסקינן", "וב\"ד", "כמקום", "שהשיירות", "מצויות", "והוא", "שהוחזקו", "לא", "יחזיר", "לא", "הוחזקו", "יחזיר"]
def context18bp14 : List String := ["ורבי", "זירא", "אמר", "לך", "מי", "קתני", "כל", "מעשה", "ב\"ד", "שנמצאו", "בב\"ד", "כל", "מעשה", "ב\"ד", "יחזיר", "קתני", "ולעולם", "דאשתכח", "אבראי"]
def words : List String := paragraph12 ++ paragraph16

def concerned (zeira crowded knownTwins : Bool) := crowded && (zeira || knownTwins)
def duplicate (sameNames sameWitnessNames : Bool) := sameNames && sameWitnessNames

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 14).take 1 = ["דרבה"]) else
  if p = «rabbi-yirmeyah» then decide ((context18bp15.drop 1).take 2 = ["ירמיה", "אמר"]) else
  false

theorem location (busy known : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (context18bp13.drop 12).take 4 = ["וב\"ד", "כמקום", "שהשיירות", "מצויות"] ∧
     (context18bp14.drop 16).take 3 = ["ולעולם", "דאשתכח", "אבראי"] ∧
     (words.drop 3).take 10 = ["במקום", "שהשיירות", "מצויות", "ואע\"ג", "שלא", "הוחזקו", "שני", "יוסף", "בן", "שמעון"] ∧
     (words.drop 15).take 3 = ["במאי", "קא", "מיפלגי"]) ∧
    (concerned true busy known ≠ concerned false busy known ↔ busy = true ∧ known = false) := by
  refine ⟨by decide, ?_⟩
  cases busy <;> cases known <;> decide

theorem testimony (parties signers : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (context18bp15.drop 7).take 11 = ["מעולם", "לא", "חתמנו", "אלא", "על", "גט", "אחד", "של", "יוסף", "בן", "שמעון"] ∧
     (words.drop 24).take 10 = ["ליחוש", "דלמא", "אתרמי", "שמא", "כשמא", "ועדים", "כעדים", "קא", "משמע", "לן"]) ∧
    ((duplicate parties signers = true ↔ parties = true ∧ signers = true) ∧ duplicate true false = false) := by
  refine ⟨by decide, ?_⟩
  cases parties <;> cases signers <;> decide

end Talmud.TwoNamesAndTheWitnessPair
