import VerifiedTalmud.Catalog
/-! 119b:8–9. The second coordinate records whether others may honor the student in the teacher’s presence. Permission tracks the teacher’s own treatment, so the opposite answers require different circumstances. Three predications recur in the same form, attributing wisdom, interpretation and righteousness to the daughters as a group. -/
namespace Talmud.HonorInTheTeachersPresence
open Catalog

def paragraph8 : List String := ["והלכתא", "חולקין", "והלכתא", "אין", "חולקין", "קשיא", "הלכתא", "אהלכתא", "הלכתא", "אהלכתא", "לא", "קשיא", "הא", "דפליג", "ליה", "רביה", "יקרא,", "הא", "דלא", "פליג", "ליה", "רביה", "יקרא"]
def paragraph9 : List String := ["תנא", "בנות", "צלפחד", "חכמניות", "הן", "דרשניות", "הן", "צדקניות", "הן"]

def words : List String := paragraph8 ++ paragraph9
abbrev consistent152 (teacher others : Bool) := teacher == others
abbrev traits152 := paragraph9.drop 3

def inPassage (p : Person) : Bool :=
  if p = «zelophehad» then decide ((words.drop 25).take 1 = ["צלפחד"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «zelophehad» = true ∧
     (words.drop 0).take 5 = ["והלכתא", "חולקין", "והלכתא", "אין", "חולקין"] ∧
     (words.drop 12).take 11 = ["הא", "דפליג", "ליה", "רביה", "יקרא,", "הא", "דלא", "פליג", "ליה", "רביה", "יקרא"]) ∧
    (consistent152 t true ≠ consistent152 t false ∧ (consistent152 t true = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «zelophehad» = true ∧
     (words.drop 24).take 8 = ["בנות", "צלפחד", "חכמניות", "הן", "דרשניות", "הן", "צדקניות", "הן"]) ∧
    (traits152.filter (· != "הן") = ["חכמניות","דרשניות","צדקניות"] ∧ (traits152.filter (· == "הן")).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HonorInTheTeachersPresence
