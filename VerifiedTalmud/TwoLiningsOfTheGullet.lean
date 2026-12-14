import VerifiedTalmud.Catalog
/-! 43a:11. If one lining is pierced without the other the animal is kosher; both pierced makes it tereifa. The gullet has two linings, outer red and inner white; either one alone pierced leaves it kosher. -/
namespace Talmud.TwoLiningsOfTheGullet
open Catalog

def words : List String := ["איבעיא", "להו", "ניקב", "הכיס", "וקורקבן", "קיים", "מאי", "תא", "שמע", "דאמר", "רב", "נחמן", "ניקב", "זה", "בלא", "זה", "כשר", "אמר", "רבא", "שני", "עורות", "יש", "לו", "לוושט", "חיצון", "אדום", "ופנימי", "לבן", "ניקב", "זה", "בלא", "זה", "כשר", "למה", "לי", "למימר", "חיצון", "אדום", "ופנימי", "לבן", "דאי", "חליף", "טרפה"]

abbrev kosherGullet (outerPierced innerPierced : Bool) : Bool := !(outerPierced && innerPierced)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 3 = ["דאמר", "רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 17).take 3 = ["אמר", "רבא", "שני"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 10 = ["תא", "שמע", "דאמר", "רב", "נחמן", "ניקב", "זה", "בלא", "זה", "כשר"]) ∧
    (kosherGullet o false = true ∧ kosherGullet true true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 9 = ["שני", "עורות", "יש", "לו", "לוושט", "חיצון", "אדום", "ופנימי", "לבן"]) ∧
    (kosherGullet false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoLiningsOfTheGullet
