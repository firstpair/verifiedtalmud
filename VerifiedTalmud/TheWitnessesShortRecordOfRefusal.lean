import VerifiedTalmud.Catalog
/-! 108a:1. The witnesses record the date and identify the girl by her father. The fixed third-person verb and the closing reference to their presence replace the first-person declarations on 107b. Compare the ordered fields as strings. This is a property of the prescribed template, without assuming that names uniquely identify people. -/
namespace Talmud.TheWitnessesShortRecordOfRefusal
open Catalog

def words : List String := ["אתי", "לאיחלופי", "בגיטא", "תקינו", "הכי", "ביום", "פלוני", "מיאנה", "פלונית", "בת", "פלוני", "באנפנא"]

abbrev form954 (date girl father : String) := ["ביום", date, "מיאנה", girl, "בת", father, "באנפנא"]

theorem textualCase (d g f : String) :
    ((words.drop 0).take 3 = ["אתי", "לאיחלופי", "בגיטא"] ∧
     (words.drop 5).take 7 = ["ביום", "פלוני", "מיאנה", "פלונית", "בת", "פלוני", "באנפנא"]) ∧
    ((form954 d g f).length = 7 ∧ (form954 d g f)[2]? = some "מיאנה" ∧ (form954 d g f)[6]? = some "באנפנא") := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, rfl, rfl⟩

theorem consequence (d g f e h j : String) :
    ((words.drop 3).take 9 = ["תקינו", "הכי", "ביום", "פלוני", "מיאנה", "פלונית", "בת", "פלוני", "באנפנא"]) ∧
    (form954 d g f = form954 e h j ↔ d = e ∧ g = h ∧ f = j) := by
  refine ⟨by decide, ?_⟩
  simp [form954]

end Talmud.TheWitnessesShortRecordOfRefusal
