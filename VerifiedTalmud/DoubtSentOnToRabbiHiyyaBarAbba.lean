import VerifiedTalmud.Catalog
/-! 63b:15–16. The flags mark an unresolved doubt and a matter of forbidden relations. He says the matter remains uncertain for him as for them. A doubt in a matter of forbidden relations requires ḥalitza; without the doubt no ḥalitza is required. -/
namespace Talmud.DoubtSentOnToRabbiHiyyaBarAbba
open Catalog

def paragraph15 : List String := ["הדור", "שלחוה", "קמיה", "דר'", "חייא", "בר", "אבא", "אמר", "כל", "הני", "שלחו", "לה", "ואזלי", "כי", "היכי", "דמספקא", "להו", "לדידהו", "הכי", "נמי", "מספקא", "לן", "לדידן"]
def paragraph16 : List String := ["הוי", "דבר", "שבערוה", "ודבר", "שבערוה", "חולצת"]

def words : List String := paragraph15 ++ paragraph16
abbrev halitza (doubtful forbiddenRelations : Bool) := doubtful && forbiddenRelations

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 4).take 4 = ["חייא", "בר", "אבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 13).take 10 = ["כי", "היכי", "דמספקא", "להו", "לדידהו", "הכי", "נמי", "מספקא", "לן", "לדידן"]) ∧
    (halitza true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 23).take 6 = ["הוי", "דבר", "שבערוה", "ודבר", "שבערוה", "חולצת"]) ∧
    (halitza false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DoubtSentOnToRabbiHiyyaBarAbba
