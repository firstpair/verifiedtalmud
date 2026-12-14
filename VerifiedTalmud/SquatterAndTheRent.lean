import VerifiedTalmud.Catalog
/-! 21a:2–3. Code 0 for no payment, 1 for Reuven and 2 for Shimon. Mari bar Mar is linked to the catalog’s Mari bar Mari, the listed variant. The Gemara explains the second ruling as a house found to belong to Shimon. -/
namespace Talmud.SquatterAndTheRent
open Catalog

def paragraph2 : List String := ["שלח", "ליה", "רבי", "אבא", "בר", "זבדא", "למרי", "בר", "מר", "בעי", "מיניה", "מרב", "הונא", "הדר", "בחצר", "חבירו", "שלא", "מדעתו", "צריך", "להעלות", "לו", "שכר", "או", "לא", "אדהכי", "נח", "נפשיה", "דרב", "הונא"]
def paragraph3 : List String := ["א\"ל", "רבה", "בר", "רב", "הונא", "הכי", "אמר", "אבא", "מרי", "משמיה", "דרב", "אינו", "צריך", "להעלות", "לו", "שכר", "והשוכר", "בית", "מראובן", "מעלה", "שכר", "לשמעון", "שמעון", "מאי", "עבידתיה", "הכי", "קאמר", "נמצא", "הבית", "של", "שמעון", "מעלה", "לו", "שכר"]

def words : List String := paragraph2 ++ paragraph3
abbrev paidTo (rented ownerIsShimon : Bool) : Nat := if rented then (if ownerIsShimon then 2 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 3).take 3 = ["אבא", "בר", "זבדא"]) else
  if p = «mari-bar-mari» then decide ((words.drop 6).take 3 = ["למרי", "בר", "מר"]) else
  if p = «rav-huna» then decide ((words.drop 11).take 2 = ["מרב", "הונא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 30).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 38).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «mari-bar-mari» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 11 = ["הדר", "בחצר", "חבירו", "שלא", "מדעתו", "צריך", "להעלות", "לו", "שכר", "או", "לא"] ∧
     (words.drop 40).take 5 = ["אינו", "צריך", "להעלות", "לו", "שכר"]) ∧
    (paidTo false o = 0) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «mari-bar-mari» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 56).take 7 = ["נמצא", "הבית", "של", "שמעון", "מעלה", "לו", "שכר"]) ∧
    (paidTo true true = 2 ∧ paidTo true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SquatterAndTheRent
