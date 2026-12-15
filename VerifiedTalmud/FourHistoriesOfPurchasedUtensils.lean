import VerifiedTalmud.Catalog
/-! 75b:17. Represent the four stated histories separately. Immersion ends each sequence even when the preceding operation differs. Among these four cases the different preparations, including no preliminary operation for an unused utensil, make the sequences distinct. -/
namespace Talmud.FourHistoriesOfPurchasedUtensils
open Catalog

def words : List String := ["ת\"ר", "הלוקח", "כלי", "תשמיש", "מן", "העובדי", "כוכבים", "דברים", "שלא", "נשתמש", "בהן", "מטבילן", "והן", "טהורין", "דברים", "שנשתמש", "בהן", "ע\"י", "צונן", "כגון", "כוסות", "וקתוניות", "וצלוחיות", "מדיחן", "ומטבילן", "והם", "טהורין", "דברים", "שנשתמש", "בהן", "ע\"י", "חמין", "כגון", "היורות", "הקומקמוסון", "ומחמי", "חמין", "מגעילן", "ומטבילן", "והן", "טהורין", "דברים", "שנשתמש", "בהן", "ע\"י", "האור", "כגון", "השפודין", "והאסכלאות", "מלבנן", "ומטבילן", "והן", "טהורין"]

inductive Use73 where
  | unused | cold | hot | fire
  deriving DecidableEq
def steps73 : Use73 → List String
  | .unused => ["immerse"]
  | .cold => ["rinse","immerse"]
  | .hot => ["scald","immerse"]
  | .fire => ["heat","immerse"]

theorem textualCase (u : Use73) :
    ((words.drop 7).take 7 = ["דברים", "שלא", "נשתמש", "בהן", "מטבילן", "והן", "טהורין"] ∧
     (words.drop 23).take 4 = ["מדיחן", "ומטבילן", "והם", "טהורין"] ∧
     (words.drop 37).take 4 = ["מגעילן", "ומטבילן", "והן", "טהורין"] ∧
     (words.drop 49).take 4 = ["מלבנן", "ומטבילן", "והן", "טהורין"]) ∧
    ((steps73 u).getLast? = some "immerse") := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u v : Use73) :
    ((words.drop 17).take 2 = ["ע\"י", "צונן"] ∧
     (words.drop 23).take 2 = ["מדיחן", "ומטבילן"] ∧
     (words.drop 30).take 2 = ["ע\"י", "חמין"] ∧
     (words.drop 37).take 2 = ["מגעילן", "ומטבילן"] ∧
     (words.drop 44).take 2 = ["ע\"י", "האור"] ∧
     (words.drop 49).take 2 = ["מלבנן", "ומטבילן"]) ∧
    (steps73 u = steps73 v ↔ u = v) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases v <;> decide

end Talmud.FourHistoriesOfPurchasedUtensils
