import VerifiedTalmud.Catalog
/-! 12b:2–4. The first flag marks a shaft with a receptacle, the second the rule that a receptacle made to be filled counts. Convex shafts have no receptacle and are fit; concave shafts are unfit. One might have said a receptacle made to be filled by the shaft is no receptacle, which would make it fit; the ruling teaches that it counts. -/
namespace Talmud.MaleAndFemaleArrowShaftRoofing
open Catalog

def paragraph2 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "סככה", "בחיצין", "זכרים", "כשרה", "בנקבות", "פסולה"]
def paragraph3 : List String := ["זכרים", "כשרה", "פשיטא", "מהו", "דתימא", "ניגזור", "זכרים", "אטו", "נקבות", "קמ\"ל"]
def paragraph4 : List String := ["(אמר", "מר)", "בנקבות", "פסולה", "פשיטא", "מהו", "דתימא", "בית", "קבול", "העשוי", "למלאות", "לא", "שמיה", "קיבול", "קמשמע", "לן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fitRoofing (receptacle fillingCounts : Bool) : Bool := !(receptacle && fillingCounts)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["סככה", "בחיצין", "זכרים", "כשרה", "בנקבות", "פסולה"]) ∧
    (fitRoofing false c = true ∧ fitRoofing true true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 9 = ["בית", "קבול", "העשוי", "למלאות", "לא", "שמיה", "קיבול", "קמשמע", "לן"]) ∧
    (fitRoofing true false = true ∧ fitRoofing true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaleAndFemaleArrowShaftRoofing
