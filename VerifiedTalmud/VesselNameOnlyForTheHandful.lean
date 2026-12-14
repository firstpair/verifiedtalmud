import VerifiedTalmud.Catalog
/-! 2b:5–7. The flags mark naming only the other vessel and naming another meal offering. Naming only the vessel, the offering satisfies the owner; naming another offering, it does not. The flags mark a change of sanctity and a change of owner. With a change of sanctity alone it satisfies the owner; with a change of owner it does not. The Gemara then asks how the mishna fits Rabba and Rava. -/
namespace Talmud.VesselNameOnlyForTheHandful
open Catalog

def paragraph5 : List String := ["הניחא", "לרב", "אשי", "דאמר", "כאן", "בקומץ", "מחבת", "לשום", "מרחשת", "כאן", "בקומץ", "מנחת", "מחבת", "לשום", "מנחת", "מרחשת"]
def paragraph6 : List String := ["מתניתין", "מנחה", "לשום", "מנחה", "היא", "אלא", "לרבה", "ורבא", "מאי", "איכא", "למימר"]
def paragraph7 : List String := ["וכי", "תימא", "כדקא", "משני", "רבה", "כאן", "בשינוי", "קדש", "כאן", "בשינוי", "בעלים"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev fulfils (namesVesselOnly namesOtherOffering : Bool) := namesVesselOnly && !namesOtherOffering
abbrev ownerCredited (changeOfSanctity changeOfOwner : Bool) := changeOfSanctity && !changeOfOwner

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["לרב", "אשי"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["ורבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 31).take 1 = ["רבה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 5 = ["כאן", "בקומץ", "מחבת", "לשום", "מרחשת"]) ∧
    (fulfils true false = true ∧ fulfils v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 32).take 6 = ["כאן", "בשינוי", "קדש", "כאן", "בשינוי", "בעלים"]) ∧
    (ownerCredited true false = true ∧ ownerCredited k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.VesselNameOnlyForTheHandful
