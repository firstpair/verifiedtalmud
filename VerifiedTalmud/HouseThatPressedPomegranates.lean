import VerifiedTalmud.Catalog
/-! 144b:3–4. The second flag marks the household of Menashya bar Menaḥem, who is not in the catalog. Rava asks whether Menashya is a tanna, and whether one household is the majority of the world. -/
namespace Talmud.HouseThatPressedPomegranates
open Catalog

def paragraph3 : List String := ["של", "בית", "מנשיא", "בר", "מנחם", "היו", "סוחטין", "ברמונים", "אמר", "רב", "נחמן", "הלכה", "כשל", "בית", "מנשיא", "בר", "מנחם"]
def paragraph4 : List String := ["א\"ל", "רבא", "לרב", "נחמן", "מנשיא", "בן", "מנחם", "תנא", "הוא", "וכי", "תימא", "הלכה", "כי", "האי", "תנא", "דסבר", "לה", "כשל", "מנשיא", "בן", "מנחם", "ומשום", "דסבר", "כמנשיא", "בן", "מנחם", "הלכה", "כמותו", "מנשיא", "בן", "מנחם", "הוי", "רובא", "דעלמא"]

def words : List String := paragraph3 ++ paragraph4
abbrev squeezingCounts (commonPractice householdPractice : Bool) := commonPractice || householdPractice
abbrev challenges (p : Person) : Option Person := if p = «rava» then some «rav-nachman-b-yaakov» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 3 = ["רב", "נחמן", "הלכה"]) else
  if p = «rava» then decide ((words.drop 18).take 3 = ["רבא", "לרב", "נחמן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["הלכה", "כשל", "בית", "מנשיא", "בר", "מנחם"]) ∧
    (squeezingCounts c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["מנשיא", "בן", "מנחם", "תנא", "הוא"]) ∧
    (challenges «rava» = some «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseThatPressedPomegranates
