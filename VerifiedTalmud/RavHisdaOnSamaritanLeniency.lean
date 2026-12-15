import VerifiedTalmud.Catalog
/-! 51a:1. The first flag marks Samaritans, the second people who extend a leniency to other matters. Rav Ḥisda says the rule was stated about Samaritans, before whom one may not permit it. The flags are as before. The reason for the Samaritans is that they extend a leniency further; these people also extend it, so the same rule applies to them. -/
namespace Talmud.RavHisdaOnSamaritanLeniency
open Catalog

def words : List String := ["אי", "אתה", "רשאי", "להתירן", "בפניהם", "אמר", "לו", "ולאו", "מי", "איתמר", "עלה", "אמר", "רב", "חסדא", "בכותאי", "כותאי", "מאי", "טעמא", "משום", "דמסרכי", "מילתא", "הנך", "אינשי", "נמי", "סרכי", "מילתא"]

abbrev mayPermitBefore (samaritans extendLeniency : Bool) : Bool := !(samaritans || extendLeniency)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 12).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 4 = ["אמר", "רב", "חסדא", "בכותאי"]) ∧
    (mayPermitBefore true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 21).take 5 = ["הנך", "אינשי", "נמי", "סרכי", "מילתא"]) ∧
    (mayPermitBefore s true = false ∧ mayPermitBefore false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavHisdaOnSamaritanLeniency
