import VerifiedTalmud.Catalog
/-! 139a:12. The flags mark that both statements come from the same period and that they differ. One preceded and one followed his hearing the matter from Rabbi Yoḥanan, his teacher, so there is no conflict. Only when they come from the same period and differ. -/
namespace Talmud.ReishLakishBeforeAndAfterHisTeacher
open Catalog

def words : List String := ["דריש", "לקיש", "אדריש", "לקיש", "לא", "קשיא", "הא", "מקמי", "דשמעיה", "מר'", "יוחנן", "רביה", "הא", "לבתר", "דשמעיה", "מר'", "יוחנן", "רביה"]

abbrev conflict (sameTime differ : Bool) : Bool := sameTime && differ

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["דריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["יוחנן", "רביה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 3 = ["הא", "מקמי", "דשמעיה"]) ∧
    (conflict false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 3 = ["הא", "לבתר", "דשמעיה"]) ∧
    (conflict s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReishLakishBeforeAndAfterHisTeacher
