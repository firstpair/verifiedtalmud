import VerifiedTalmud.Catalog
/-! 23a:7–8. Concern 1 is that the animal may die, concern 2 that it may run away. The first flag selects the concern of death; the carcass of an elephant still stands ten handbreadths high. -/
namespace Talmud.AnimalAsSukkaWall
open Catalog

def paragraph7 : List String := ["עשאה", "לבהמה", "דופן", "לסוכה", "ר\"מ", "פוסל", "ור'", "יהודה", "מכשיר", "שהיה", "רבי", "מאיר", "אומר", "כל", "דבר", "שיש", "בו", "רוח", "חיים", "אין", "עושין", "אותו", "לא", "דופן", "לסוכה", "ולא", "לחי", "למבוי", "ולא", "פסין", "לביראות", "ולא", "גולל", "לקבר", "משום", "רבי", "יוסי", "הגלילי", "אמרו", "אף", "אין", "כותבין", "עליו", "גיטי", "נשים"]
def paragraph8 : List String := ["מ\"ט", "דר'", "מאיר", "אביי", "אמר", "שמא", "תמות", "רבי", "זירא", "אמר", "שמא", "תברח", "בפיל", "קשור", "כולי", "עלמא", "לא", "פליגי", "דאי", "נמי", "מיית", "יש", "בנבלתו", "י'", "כי", "פליגי", "בפיל", "שאינו", "קשור", "למאן", "דאמר", "שמא", "תמות", "לא", "חיישינן", "למאן", "דאמר", "גזרה", "שמא", "תברח", "חיישינן"]

def words : List String := paragraph7 ++ paragraph8
def concern (p : Person) : Nat := if p = «abaye» then 1 else if p = «rav-zera» then 2 else 0
abbrev meirInvalid (worryDeath tied : Bool) := !worryDeath && !tied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 3 = ["רבי", "מאיר", "אומר"]) else
  if p = «abaye» then decide ((words.drop 48).take 1 = ["אביי"]) else
  if p = «rav-zera» then decide ((words.drop 52).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 48).take 9 = ["אביי", "אמר", "שמא", "תמות", "רבי", "זירא", "אמר", "שמא", "תברח"]) ∧
    (concern «abaye» = 1 ∧ concern «rav-zera» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 57).take 6 = ["בפיל", "קשור", "כולי", "עלמא", "לא", "פליגי"]) ∧
    (meirInvalid d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AnimalAsSukkaWall
