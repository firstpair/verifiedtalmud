import VerifiedTalmud.Catalog
/-! 66b:5–6. The flags mark a blow by the husband and a blow by the wife. Number the teachings zero and one in the order cited. -/
namespace Talmud.TwoBaraitotAtRavNahman
open Catalog

def paragraph5 : List String := ["יתיב", "רבה", "ורב", "יוסף", "בשילהי", "פרקיה", "דרב", "נחמן", "ויתבי", "וקאמרי", "תניא", "כותיה", "דרב", "יהודה", "ותניא", "כותיה", "דרבי", "אמי", "תניא", "כותיה", "דר'", "אמי", "עבדי", "צאן", "ברזל", "יוצאין", "בשן", "ועין", "לאיש", "אבל", "לא", "לאשה"]
def paragraph6 : List String := ["תניא", "כותיה", "דרב", "יהודה", "המכנסת", "שום", "לבעלה", "אם", "רצה", "הבעל", "למכור", "לא", "ימכור", "ולא", "עוד", "אלא", "אפילו", "הכניס", "לה", "שום", "משלו", "אם", "רצה", "הבעל", "למכור", "לא", "ימכור", "מכרו", "שניהם", "לפרנסה", "זה", "היה", "מעשה", "לפני", "רשב\"ג", "ואמר", "הבעל", "מוציא", "מיד", "הלקוחות"]

def words : List String := paragraph5 ++ paragraph6
abbrev freedBy (husbandStruck wifeStruck : Bool) := husbandStruck
abbrev supports (n : Nat) : Option Person := if n = 0 then some «rabbi-ammi» else if n = 1 then some «rav-yehudah-b-yechezkel» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 2 = ["רבה", "ורב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 1 = ["יוסף"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["דרב", "נחמן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["דרב", "יהודה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 16).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase (h w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 25).take 7 = ["יוצאין", "בשן", "ועין", "לאיש", "אבל", "לא", "לאשה"]) ∧
    (freedBy h w = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 32).take 7 = ["תניא", "כותיה", "דרב", "יהודה", "המכנסת", "שום", "לבעלה"]) ∧
    (supports 0 = some «rabbi-ammi» ∧ supports 1 = some «rav-yehudah-b-yechezkel») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoBaraitotAtRavNahman
