import VerifiedTalmud.Catalog
/-! 21a:1–2. Rabbi Avin bar Hiyya challenges Rabbi Avin bar Kahana at 20b:16 and following. Model a finite prefix of the forced answer, adding one offspring with an indicator for female. The next mishna treats descendants of firstborn and tithe substitutes separately from the preceding guilt-offering discussion. The two lineage flags apply at any generation. -/
namespace Talmud.FemaleLineAndTheSeparateSubstituteRule
open Catalog

def paragraph1 : List String := ["עצמו", "לא", "הכא", "במאי", "עסקינן", "כגון", "שילדה", "נקבה", "ועד", "סוף", "העולם", "לא", "אוליד", "חד", "זכר", "א\"ל", "משנינא", "שינויי", "דחיקי", "בבלאי", "כגון", "שילדה", "נקבות", "עד", "סוף", "העולם"]
def paragraph2 : List String := ["מתני׳", "תמורת", "הבכור", "והמעשר", "ולדן", "ולד", "ולדן", "עד", "סוף", "העולם", "הרי", "אלו", "כבכור", "וכמעשר", "ויאכלו", "במומן", "לבעלים"]

def words : List String := paragraph1 ++ paragraph2
def context20bp16 : List String := ["בעא", "מיניה", "רבי", "אבין", "בר", "חייא", "מר'", "אבין", "בר", "כהנא", "הפריש", "נקבה", "לאשם", "בנה", "מהו", "שיקרב", "לעולה", "ותיפשוט", "ליה", "מדר'", "יוסי", "ברבי", "חנינא", "דאמר", "מודה", "רבי", "אליעזר", "לא", "שמיע", "ליה"]
abbrev femaleLine2027 (total females : Nat) := total = females
abbrev permitted2027 (firstborn tithe blemish : Bool) := (firstborn || tithe) && blemish
def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((context20bp16.drop 2).take 4 = ["רבי", "אבין", "בר", "חייא"]) else
  if p = «rebbi-abbin-b-cahana» then decide ((context20bp16.drop 6).take 4 = ["מר'", "אבין", "בר", "כהנא"]) else
  false

theorem textualCase (n f b : Nat) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rebbi-abbin-b-cahana» = true ∧
     (words.drop 5).take 3 = ["כגון", "שילדה", "נקבה"] ∧
     (words.drop 20).take 6 = ["כגון", "שילדה", "נקבות", "עד", "סוף", "העולם"]) ∧
    (f ≤ n → b ≤ 1 → (femaleLine2027 (n+1) (f+b) ↔ femaleLine2027 n f ∧ b = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold femaleLine2027
  omega

theorem consequence (a b : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rebbi-abbin-b-cahana» = true ∧
     (words.drop 27).take 9 = ["תמורת", "הבכור", "והמעשר", "ולדן", "ולד", "ולדן", "עד", "סוף", "העולם"] ∧
     (words.drop 40).take 3 = ["ויאכלו", "במומן", "לבעלים"]) ∧
    (permitted2027 a b true ≠ permitted2027 a b false ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FemaleLineAndTheSeparateSubstituteRule
