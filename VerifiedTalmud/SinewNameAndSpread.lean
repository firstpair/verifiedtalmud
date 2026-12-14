import VerifiedTalmud.Catalog
/-! 91a:19–20. The flag marks the sinew remaining in its place. Rabbi Yehoshua ben Levi derives the name from its moving. Count Jacob as one member of a community of n who observe the prohibition. -/
namespace Talmud.SinewNameAndSpread
open Catalog

def paragraph19 : List String := ["ואמר", "רבי", "יהושע", "בן", "לוי", "למה", "נקרא", "שמו", "גיד", "הנשה", "שנשה", "ממקומו", "ועלה", "וכן", "הוא", "אומר", "(ירמיהו", "נא,", "ל)", "נשתה", "גבורתם", "היו", "לנשים"]
def paragraph20 : List String := ["אמר", "ר'", "יוסי", "ברבי", "חנינא", "מאי", "דכתיב", "(ישעיהו", "ט,", "ז)", "דבר", "שלח", "ביעקב", "ונפל", "בישראל", "דבר", "שלח", "ביעקב", "זה", "גיד", "הנשה", "ונפל", "בישראל", "שפשט", "איסורו", "בכל", "ישראל"]

def words : List String := paragraph19 ++ paragraph20
abbrev displaced (inPlace : Bool) := !inPlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 25).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «jacob» then decide ((words.drop 35).take 1 = ["ביעקב"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 10).take 3 = ["שנשה", "ממקומו", "ועלה"]) ∧
    (displaced p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 38).take 12 = ["דבר", "שלח", "ביעקב", "זה", "גיד", "הנשה", "ונפל", "בישראל", "שפשט", "איסורו", "בכל", "ישראל"]) ∧
    (1 ≤ n → (n - 1) + 1 = n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SinewNameAndSpread
