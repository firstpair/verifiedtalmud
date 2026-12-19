import VerifiedTalmud.Catalog
/-! 47b:2. Not exempt. Only by his blood. -/
namespace Talmud.HeiferDoesNotExemptKiller
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "מנין", "שאם", "נערפה", "העגלה", "ואח\"כ", "נמצא", "ההורג", "שאין", "פוטרת", "אותו", "ת\"ל", "(במדבר", "לה,", "לג)", "ולארץ", "לא", "יכופר", "לדם", "אשר", "שפך", "בה", "כי", "אם", "בדם", "שפכו"]

abbrev exempt3568 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 10 = ["מנין", "שאם", "נערפה", "העגלה", "ואח\"כ", "נמצא", "ההורג", "שאין", "פוטרת", "אותו"]) ∧
    (exempt3568 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 4 = ["כי", "אם", "בדם", "שפכו"]) ∧
    (exempt3568 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeiferDoesNotExemptKiller
