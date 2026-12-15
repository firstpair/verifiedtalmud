import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:3–4. The first flag marks Beit Hillel’s view, the second that the dust must come from the Tabernacle floor. Beit Shammai find no ash called dust, so never. Beit Hillel find ash called dust; the dilemma is whether “on the floor of the Tabernacle” rules ashes out or is needed for Issi ben Yehuda and Isi ben Menaḥem. -/
namespace Talmud.AshesForTheSotasDust
open Catalog

def paragraph3 : List String := ["איבעיא", "להו", "אין", "שם", "עפר", "מהו", "שיתן", "אפר", "אליבא", "דבית", "שמאי", "לא", "תיבעי", "לך", "דאמרי", "לא", "מצינו", "אפר", "שקרוי", "עפר"]
def paragraph4 : List String := ["כי", "תיבעי", "לך", "אליבא", "דבית", "הלל", "דאמרי", "מצינו", "אפר", "שקרוי", "עפר", "מאי", "אע\"ג", "דאיקרי", "עפר", "הכא", "בקרקע", "המשכן", "כתיב", "או", "דילמא", "האי", "בקרקע", "המשכן", "לכדאיסי", "בן", "יהודה", "ולכדאיסי", "בן", "מנחם", "הוא", "דאתי"]

def words : List String := paragraph3 ++ paragraph4
abbrev ashOk (hillel floorRequired : Bool) : Bool := hillel && !floorRequired

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 44).take 3 = ["לכדאיסי", "בן", "יהודה"]) else
  if p = «isi-b-menahem» then decide ((words.drop 47).take 3 = ["ולכדאיסי", "בן", "מנחם"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     inPassage «isi-b-menahem» = true ∧
     (words.drop 15).take 5 = ["לא", "מצינו", "אפר", "שקרוי", "עפר"]) ∧
    (ashOk false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (h f : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     inPassage «isi-b-menahem» = true ∧
     (words.drop 16).take 4 = ["מצינו", "אפר", "שקרוי", "עפר"]) ∧
    (ashOk h f = true ↔ h = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.AshesForTheSotasDust
