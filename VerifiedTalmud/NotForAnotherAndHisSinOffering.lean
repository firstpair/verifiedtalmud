import VerifiedTalmud.Catalog
/-! 8a:3–4. “For him”: for him and not for another. The flags mark intent for the owner and for another. As Rav Huna son of Rav Yehoshua said: “sin offering … his sin offering”, the repetition makes it a requirement. The flags mark the doubled word and the requirement it teaches. -/
namespace Talmud.NotForAnotherAndHisSinOffering
open Catalog

def paragraph3 : List String := ["אשכחן", "שנוי", "קדש", "שנוי", "בעלים", "מנלן", "אמר", "קרא", "עליו", "עליו", "ולא", "על", "חבירו"]
def paragraph4 : List String := ["אשכחן", "למצוה", "לעכב", "מנלן", "כדאמר", "רב", "הונא", "בריה", "דרב", "יהושע", "חטאת", "חטאתו", "הכא", "נמי", "חטאת", "חטאתו"]

def words : List String := paragraph3 ++ paragraph4
abbrev fitForOwner (forOwner forOther : Bool) := forOwner && !forOther
abbrev disqualifies (doubled required : Bool) := doubled && required

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 17).take 6 = ["כדאמר", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (o a : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 8).take 5 = ["עליו", "עליו", "ולא", "על", "חבירו"]) ∧
    (fitForOwner o a = true ↔ o = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 23).take 2 = ["חטאת", "חטאתו"]) ∧
    (disqualifies d r = true ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.NotForAnotherAndHisSinOffering
