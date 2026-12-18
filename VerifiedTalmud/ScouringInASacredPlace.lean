import VerifiedTalmud.Catalog
/-! 94b:7. A sacred place. Scoured and rinsed. -/
namespace Talmud.ScouringInASacredPlace
open Catalog

def words : List String := ["הכיבוס", "במקום", "קדוש", "כו':", "מנא", "הני", "מילי", "דת\"ר", "(ויקרא", "ו,", "כ)", "תכבס", "במקום", "קדוש", "שבירת", "כלי", "חרס", "מניין", "ת\"ל", "(ויקרא", "ו,", "כא)", "וכלי", "חרס", "אשר", "תבושל", "בו", "ישבר", "מריקה", "ושטיפה", "בכלי", "נחשת", "מנין", "ת\"ל", "(ויקרא", "ו,", "כא)", "ואם", "בכלי", "נחשת", "בושלה", "ומורק", "ושוטף", "במים:"]

abbrev acts3233 : List String := ["laundering","breaking","scouring and rinsing"]

theorem textualCase  :
    ((words.drop 11).take 3 = ["תכבס", "במקום", "קדוש"]) ∧
    (acts3233.head? = some "laundering") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 3 = ["ומורק", "ושוטף", "במים:"]) ∧
    (acts3233.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScouringInASacredPlace
