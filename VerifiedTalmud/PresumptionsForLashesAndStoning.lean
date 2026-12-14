import VerifiedTalmud.Catalog
/-! 80a:3–4. The first flag records that her neighbors presumed her a menstruant. Count the man, the woman, the boy and the girl who grew up in one house. -/
namespace Talmud.PresumptionsForLashesAndStoning
open Catalog

def paragraph3 : List String := ["מלקין", "על", "החזקות", "כרב", "יהודה", "דאמר", "רב", "יהודה", "הוחזקה", "נדה", "בשכינותיה", "בעלה", "לוקה", "עליה", "משום", "נדה"]
def paragraph4 : List String := ["סוקלין", "ושורפין", "על", "החזקות", "כדרבה", "בר", "רב", "הונא", "דאמר", "רבה", "בר", "רב", "הונא", "איש", "ואשה", "תינוק", "ותינוקת", "שהגדילו", "בתוך", "הבית", "נסקלין", "זה", "על", "זה", "ונשרפין", "זה", "על", "זה"]

def words : List String := paragraph3 ++ paragraph4
abbrev lashed (presumedMenstruant relations : Bool) := presumedMenstruant && relations

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["רב", "יהודה"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 25).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 8).take 8 = ["הוחזקה", "נדה", "בשכינותיה", "בעלה", "לוקה", "עליה", "משום", "נדה"]) ∧
    (lashed p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m w b g : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 29).take 7 = ["איש", "ואשה", "תינוק", "ותינוקת", "שהגדילו", "בתוך", "הבית"]) ∧
    (m = 1 → w = 1 → b = 1 → g = 1 → m + w + b + g = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PresumptionsForLashesAndStoning
