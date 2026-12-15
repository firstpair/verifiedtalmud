import VerifiedTalmud.Catalog
import VerifiedTalmud.JeremiahFirstInTheBerakhotAccount
/-! 18a:24–25. Import the compared order directly from Berakhot. These are alternatives for the same answer. Compare membership without deciding authorship. -/
namespace Talmud.ZevidFirstInTheEruvinAccount
open Catalog

def paragraph24 : List String := ["בשלמא", "למאן", "דאמר", "פרצוף", "היינו", "דכתיב", "(בראשית", "ב,", "כא)", "ויסגור", "בשר", "תחתנה", "אלא", "למאן", "דאמר", "זנב", "מאי", "ויסגור", "בשר", "תחתנה"]
def paragraph25 : List String := ["אמר", "רב", "זביד", "ואיתימא", "ר'", "ירמיה", "ואיתימא", "רב", "נחמן", "בר", "יצחק", "לא", "נצרכה", "אלא", "למקום", "חתך"]

def words : List String := paragraph24 ++ paragraph25
abbrev readings := [«rav-zevid»,«rabbi-yirmeyah»,«rav-nahman-b-yitzhak»]
abbrev otherOrder := Talmud.JeremiahFirstInTheBerakhotAccount.readings

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 21).take 2 = ["רב", "זביד"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 25).take 1 = ["ירמיה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 27).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 20).take 11 = ["אמר", "רב", "זביד", "ואיתימא", "ר'", "ירמיה", "ואיתימא", "רב", "נחמן", "בר", "יצחק"]) ∧
    (readings ≠ otherOrder ∧ readings.drop 2 = otherOrder.drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 12).take 4 = ["אלא", "למאן", "דאמר", "זנב"] ∧
     (words.drop 31).take 5 = ["לא", "נצרכה", "אלא", "למקום", "חתך"]) ∧
    (∀ p : Person, p ∈ readings ↔ p ∈ otherOrder) := by
  refine ⟨by decide, ?_⟩
  intro p; simp [readings, otherOrder, Talmud.JeremiahFirstInTheBerakhotAccount.readings]; exact or_left_comm

end Talmud.ZevidFirstInTheEruvinAccount
