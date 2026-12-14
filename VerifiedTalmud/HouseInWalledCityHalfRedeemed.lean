import VerifiedTalmud.Catalog
/-! 20b:13–14. The first flag marks an ancestral field, the second that the shared word “its redemption” carries the field’s rule over. Either way partial redemption is barred. Perhaps the verse barred partial redemption only where it said so, for the field; for a house the analogy would not apply and partial redemption would be allowed. -/
namespace Talmud.HouseInWalledCityHalfRedeemed
open Catalog

def paragraph13 : List String := ["בעא", "מיניה", "רב", "הונא", "בר", "חיננא", "מרב", "ששת", "המוכר", "בית", "בבתי", "ערי", "חומה", "נגאל", "לחצאין", "או", "אינו", "נגאל", "לחצאין", "גאולתו", "גאולתו", "משדה", "אחוזה", "גמר", "מה", "שדה", "אחוזה", "אינה", "נגאלת", "לחצאין", "אף", "האי", "נמי", "אינו", "נגאל", "לחצאין"]
def paragraph14 : List String := ["או", "דילמא", "היכא", "דגלי", "גלי", "היכא", "דלא", "גלי", "לא", "גלי"]

def words : List String := paragraph13 ++ paragraph14
abbrev partialOK (isField analogyApplies : Bool) := !isField && !analogyApplies

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chinana» then decide ((words.drop 2).take 6 = ["רב", "הונא", "בר", "חיננא", "מרב", "ששת"]) else
  if p = «rav-sheshet» then decide ((words.drop 6).take 3 = ["מרב", "ששת", "המוכר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 24).take 6 = ["מה", "שדה", "אחוזה", "אינה", "נגאלת", "לחצאין"]) ∧
    (partialOK true a = false ∧ partialOK false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 38).take 8 = ["היכא", "דגלי", "גלי", "היכא", "דלא", "גלי", "לא", "גלי"]) ∧
    (partialOK f false = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HouseInWalledCityHalfRedeemed
