import VerifiedTalmud.Catalog
/-! 64b:7–8. Record the two authorities in the order he invokes them. The flag marks a slave like Dari, who is idle. Rava limits Rav Naḥman’s ruling to such a slave, while the ruling in Rav’s name exempts in general. -/
namespace Talmud.SeizedSlaveLabor
open Catalog

def paragraph7 : List String := ["רב", "יוסף", "בר", "חמא", "תקיף", "עבדי", "דאינשי", "דמסיק", "בהו", "זוזי", "ועביד", "בהו", "עבידתא", "א\"ל", "רבא", "בריה", "מ\"ט", "עביד", "מר", "הכי", "א\"ל", "אנא", "כרב", "נחמן", "סבירא", "לי", "דאמר", "רב", "נחמן", "עבדא", "נהום", "כריסיה", "לא", "שוי"]
def paragraph8 : List String := ["א\"ל", "אימור", "דאמר", "רב", "נחמן", "כגון", "דארי", "עבדיה", "דמרקיד", "בי", "כובי", "עבדי", "אחריני", "מי", "אמר", "א\"ל", "אנא", "כי", "הא", "דרב", "דניאל", "בר", "רב", "קטינא", "אמר", "רב", "סבירא", "לי", "דאמר", "התוקף", "עבדו", "של", "חבירו", "ועשה", "בו", "מלאכה", "פטור"]

def words : List String := paragraph7 ++ paragraph8
abbrev followed (second : Bool) : Person := if second then «rav» else «rav-nachman-b-yaakov»
abbrev nachmanExempt (idle : Bool) := idle
abbrev ravExempt (_idle : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chama» then decide ((words.drop 1).take 3 = ["יוסף", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["רבא", "בריה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 22).take 2 = ["כרב", "נחמן"]) else
  if p = «rebbi-daniel-b-rav-qatina» then decide ((words.drop 54).take 4 = ["דניאל", "בר", "רב", "קטינא"]) else
  if p = «rav» then decide ((words.drop 58).take 3 = ["אמר", "רב", "סבירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rebbi-daniel-b-rav-qatina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 5 = ["אנא", "כרב", "נחמן", "סבירא", "לי"]) ∧
    (followed false = «rav-nachman-b-yaakov» ∧ followed true = «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rebbi-daniel-b-rav-qatina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 6 = ["כגון", "דארי", "עבדיה", "דמרקיד", "בי", "כובי"] ∧
     (words.drop 63).take 8 = ["התוקף", "עבדו", "של", "חבירו", "ועשה", "בו", "מלאכה", "פטור"]) ∧
    (nachmanExempt i ≠ ravExempt i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SeizedSlaveLabor
