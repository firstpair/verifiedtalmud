import VerifiedTalmud.Catalog
/-! 98b:14. RECONCILIATION The two heights refer to distinct starting levels. No assumption equates the lengths of the two rooms. -/
namespace Talmud.TempleDatum
open Catalog

def dimensions : List String := ["רבי", "חנינא", "נפק", "לקרייתא", "רמו", "ליה", "קראי", "אהדדי", "כתיב", "(מלכים", "א", "ו,", "ב)", "והבית", "אשר", "בנה", "המלך", "שלמה", "לה'", "ששים", "אמה", "ארכו", "ועשרים", "רחבו", "ושלשים", "אמה", "קומתו", "וכתיב", "(מלכים", "א", "ו,", "כ)", "ולפני", "הדביר", "עשרים", "אמה", "אורך", "ועשרים", "אמה", "רחב", "ועשרים", "אמה", "קומתו", "אמר", "להו", "כי", "קא", "חשיב", "משפת", "כרובים", "ולמעלה"]

def reconcile (building reader : Person) (base top : Nat) :=
  building = «king-solomon» ∧ reader = «rabbi-chanina-b-chama» ∧ top = 30 ∧ base + 20 = top

theorem unique (x t : Nat) :
    reconcile «king-solomon» «rabbi-chanina-b-chama» x t ↔ x = 10 ∧ t = 30 := by
  simp [reconcile]; omega

theorem sameOrigin (x t : Nat) (h : reconcile «king-solomon» «rabbi-chanina-b-chama» x t) :
    t - x = 20 ∧ x ≠ 0 := by
  rw [unique] at h; omega

theorem heights : dimensions[24]? = some "ושלשים" ∧ dimensions[40]? = some "ועשרים" ∧
    dimensions[26]? = dimensions[42]? := by decide

end Talmud.TempleDatum
