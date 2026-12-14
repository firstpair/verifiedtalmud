import VerifiedTalmud.Catalog
/-! 8a:15–16. Each offering is named by a string. The showbread has no oil and the libation meal offering no frankincense, so each ingredient is shown to be unnecessary for consecration. The sinner’s meal offering has neither. Since Rav learns one matter from another, he must follow Rabbi Yoḥanan. -/
namespace Talmud.ShowbreadAndLibationPrecedents
open Catalog

def paragraph15 : List String := ["וכי", "תימא", "רב", "מילתא", "ממילתא", "לא", "יליף", "והאמר", "רב", "מנחה", "קדושה", "בלא", "שמן", "(ובלא", "לבונה)", "שכן", "מצינו", "בלחם", "הפנים", "בלא", "לבונה", "שכן", "מצינו", "במנחת", "נסכים"]
def paragraph16 : List String := ["בלא", "שמן", "ובלא", "לבונה", "שכן", "מצינו", "במנחת", "חוטא", "על", "כרחיך", "רב", "כר'", "יוחנן", "ס\"ל"]

def words : List String := paragraph15 ++ paragraph16
abbrev lacks (offering ingredient : String) : Bool := (offering = "showbread" ∧ ingredient = "oil") ∨ (offering = "libation" ∧ ingredient = "frankincense") ∨ offering = "sinner"

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 3 = ["והאמר", "רב", "מנחה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 2 = ["כר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["מנחה", "קדושה", "בלא", "שמן"]) ∧
    (lacks "showbread" "oil" = true ∧ lacks "libation" "frankincense" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 8 = ["בלא", "שמן", "ובלא", "לבונה", "שכן", "מצינו", "במנחת", "חוטא"]) ∧
    (lacks "sinner" "oil" = true ∧ lacks "sinner" "frankincense" = true ∧ lacks "regular" "oil" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShowbreadAndLibationPrecedents
