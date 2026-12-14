import VerifiedTalmud.Catalog
/-! 50b:1. The first flag says all of the attaching tissue was removed, the second that enough remains to grip. Rav Naḥman says the animal is kosher even if all of it was removed, provided a grip remains; if not all was removed it is kosher in any case. It applies only when enough remains to grip; Abaye then measures it as a hand’s grip. With all removed and no grip, the animal is a tereifa. -/
namespace Talmud.WhereTheRectumIsAttached
open Catalog

def words : List String := ["בוקי", "סריקי", "הכי", "אמר", "רב", "נחמן", "מקום", "הדבק", "אפילו", "ניטל", "כולו", "כשר", "והוא", "שנשתייר", "בו", "כדי", "תפיסה", "וכמה", "אמר", "אביי", "כמלא", "בטדא", "בתורא:"]

abbrev kosherAfterRemoval (removedAll gripRemains : Bool) : Bool := !removedAll || gripRemains

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 4 = ["הכי", "אמר", "רב", "נחמן"]) else
  if p = «abaye» then decide ((words.drop 17).take 3 = ["וכמה", "אמר", "אביי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 6 = ["מקום", "הדבק", "אפילו", "ניטל", "כולו", "כשר"]) ∧
    (kosherAfterRemoval true true = true ∧ kosherAfterRemoval false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 5 = ["והוא", "שנשתייר", "בו", "כדי", "תפיסה"]) ∧
    (kosherAfterRemoval true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereTheRectumIsAttached
