import VerifiedTalmud.Catalog
/-! 65a:2–4. Restrict to the matters compared in the paragraph. Prayer is already excepted at the lower degree of intoxication. Test both possible classifications. Prayer alone cannot identify the level, while an exemption in a second listed matter can. -/
namespace Talmud.HaninaLotBoundary
open Catalog

def paragraph2 : List String := ["מיתיבי", "שיכור", "מקחו", "מקח", "וממכרו", "ממכר", "עבר", "עבירה", "שיש", "בה", "מיתה", "ממיתין", "אותו", "מלקות", "מלקין", "אותו", "כללו", "של", "דבר", "הרי", "הוא", "כפיקח", "לכל", "דבריו", "אלא", "שפטור", "מן", "התפלה"]
def paragraph3 : List String := ["מאי", "יכולני", "לפטור", "דקאמר", "נמי", "מדין", "תפלה"]
def paragraph4 : List String := ["אמר", "רבי", "חנינא", "ל\"ש", "אלא", "שלא", "הגיע", "לשכרותו", "של", "לוט", "אבל", "הגיע", "לשכרותו", "של", "לוט", "פטור", "מכולם:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev exempt (lotLevel prayer : Bool) := lotLevel || prayer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 37).take 1 = ["חנינא"]) else
  if p = «lot» then decide ((words.drop 44).take 1 = ["לוט"]) else
  false

theorem textualCase (prayer : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «lot» = true ∧
     (words.drop 24).take 4 = ["אלא", "שפטור", "מן", "התפלה"] ∧
     (words.drop 45).take 7 = ["אבל", "הגיע", "לשכרותו", "של", "לוט", "פטור", "מכולם:"]) ∧
    (exempt false prayer ≠ exempt true prayer ↔ prayer = false) := by
  refine ⟨by decide, ?_⟩
  cases prayer <;> decide

theorem consequence (level : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «lot» = true ∧
     (words.drop 35).take 10 = ["אמר", "רבי", "חנינא", "ל\"ש", "אלא", "שלא", "הגיע", "לשכרותו", "של", "לוט"]) ∧
    ((exempt level true = true ∧ exempt level false = true) ↔ level = true) := by
  refine ⟨by decide, ?_⟩
  cases level <;> decide

end Talmud.HaninaLotBoundary
