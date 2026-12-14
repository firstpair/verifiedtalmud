import VerifiedTalmud.Catalog
/-! 10a:8. The first flag marks that the source was found; the second marks the view attributed to Rabbi Meir, whose name is abbreviated in the paragraph and is therefore not linked. The case is made to depend on the same dispute: on the first view the house still needs a search, on the other it does not. -/
namespace Talmud.SearchedAndFoundNoLeaven
open Catalog

def words : List String := ["על", "ובדק", "ולא", "אשכח", "פלוגתא", "דר\"מ", "ורבנן", "דתנן", "היה", "ר\"מ", "אומר", "כל", "דבר", "שבחזקת", "טומאה", "לעולם", "הוא", "בטומאתו", "עד", "שיודע", "לך", "הטומאה", "היכן", "היא"]

abbrev presumed (found accordingToMeir : Bool) := !found && accordingToMeir

theorem textualCase (f m : Bool) :
    ((words.drop 11).take 13 = ["כל", "דבר", "שבחזקת", "טומאה", "לעולם", "הוא", "בטומאתו", "עד", "שיודע", "לך", "הטומאה", "היכן", "היא"]) ∧
    (presumed f m = true ↔ (f = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence  :
    ((words.drop 0).take 4 = ["על", "ובדק", "ולא", "אשכח"]) ∧
    (presumed false true = true ∧ presumed false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SearchedAndFoundNoLeaven
