import VerifiedTalmud.Catalog
/-! 29b:2. The first flag marks withholding a hired worker’s wages, the second arrogance; each is one of the four sins. Weigh each of the other three sins as one. Arrogance weighs as much as all of them together. -/
namespace Talmud.ArroganceAgainstAllTheOthers
open Catalog

def words : List String := ["אמר", "רב", "בשביל", "ארבעה", "דברים", "נכסי", "בעלי", "בתים", "יוצאין", "לטמיון", "על", "כובשי", "שכר", "שכיר", "ועל", "עושקי", "שכר", "שכיר", "ועל", "שפורקין", "עול", "מעל", "צואריהן", "ונותנין", "על", "חבריהן", "ועל", "גסות", "הרוח", "וגסות", "הרוח", "כנגד", "כולן", "אבל", "בענוים", "כתיב", "(תהלים", "לז,", "יא)", "וענוים", "יירשו", "ארץ", "והתענגו", "על", "רוב", "שלום:"]

abbrev loseProperty (withholdsWages arrogant : Bool) := withholdsWages || arrogant
abbrev weight (arrogance : Bool) : Nat := if arrogance then 3 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "בשביל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 5 = ["נכסי", "בעלי", "בתים", "יוצאין", "לטמיון"]) ∧
    (loseProperty true a = true ∧ loseProperty false true = true ∧ loseProperty false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 29).take 4 = ["וגסות", "הרוח", "כנגד", "כולן"]) ∧
    (weight true = weight false + weight false + weight false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArroganceAgainstAllTheOthers
