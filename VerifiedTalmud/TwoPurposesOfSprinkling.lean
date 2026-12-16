import VerifiedTalmud.Catalog
/-! 69a:7. The challenge assumes that even the rabbinic restriction on sprinkling stands when the purpose is enabling a priest to eat teruma on Shabbat. He takes the case to be preparation for the Paschal offering. The proof distinguishes the two readings without deciding the competing arguments. -/
namespace Talmud.TwoPurposesOfSprinkling
open Catalog

def words : List String := ["ר\"ע", "נמי", "כי", "אותביה", "הזאה", "דתרומה", "אותביה", "שהיא", "מצוה", "והיא", "משום", "שבות", "והוא", "סבר", "הזאה", "דפסח", "קא", "מותיב", "ליה"]

abbrev objection268 (teruma : Bool) := if teruma then "rabbinic restriction stands" else "disputed Passover preparation"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 8 = ["הזאה", "דתרומה", "אותביה", "שהיא", "מצוה", "והיא", "משום", "שבות"]) ∧
    (objection268 true = "rabbinic restriction stands") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 7 = ["והוא", "סבר", "הזאה", "דפסח", "קא", "מותיב", "ליה"]) ∧
    (objection268 t = objection268 true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoPurposesOfSprinkling
