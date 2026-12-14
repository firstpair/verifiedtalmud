import VerifiedTalmud.Catalog
/-! 97b:15–17. A true flag marks a caravan. The second flag records that the water acquired a Sabbath residence. The cask is assumed to have one in both cases. Rav Ashi’s different reading, following Rabbi Yoḥanan ben Nuri, is not modeled. -/
namespace Talmud.CaskInACaravan
open Catalog

def paragraph15 : List String := ["מתיב", "רב", "יוסף", "ר'", "יהודה", "אומר", "בשיירא", "נותן", "אדם", "חבית", "לחבירו", "וחבירו", "לחבירו", "בשיירא", "אין", "שלא", "בשיירא", "לא", "אלא", "אמר", "רב", "יוסף", "כי", "תנן", "נמי", "במתניתין", "בשיירא", "תנן"]
def paragraph16 : List String := ["אביי", "אמר", "בשיירא", "אפי'", "חבית", "שקנתה", "שביתה", "ומים", "שקנו", "שביתה", "שלא", "בשיירא", "חבית", "שקנתה", "שביתה", "ומים", "שלא", "קנו", "שביתה"]
def paragraph17 : List String := ["רב", "אשי", "אמר", "הכא", "בחבית", "דהפקר", "עסקינן", "ומים", "דהפקר", "עסקינן", "ומאן", "אמרו", "לו", "רבי", "יוחנן", "בן", "נורי", "היא", "דאמר", "חפצי", "הפקר", "קונין", "שביתה", "ומאי", "לא", "תהלך", "זו", "יותר", "מרגלי", "הבעלים", "לא", "יהלכו", "אלו", "יותר", "מכלים", "שיש", "להם", "בעלים:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev yosefPermits (caravan : Bool) := caravan
abbrev abayePermits (caravan waterRested : Bool) := caravan || !waterRested

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 28).take 2 = ["אביי", "אמר"]) else
  if p = «rav-ashi» then decide ((words.drop 47).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 61).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 13).take 5 = ["בשיירא", "אין", "שלא", "בשיירא", "לא"]) ∧
    (yosefPermits c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 38).take 9 = ["שלא", "בשיירא", "חבית", "שקנתה", "שביתה", "ומים", "שלא", "קנו", "שביתה"]) ∧
    (abayePermits true w = true ∧ (abayePermits false w = true ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CaskInACaravan
