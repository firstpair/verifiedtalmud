import VerifiedTalmud.Catalog
/-! 10b:14–15. The flags mark Ravina’s view, an agent subject to liability, and an agent free to act or not. For Rav Sama only the agent’s freedom matters. An Israelite told by a priest to betroth a divorcée for him is not himself liable but is free to refuse: Ravina holds the sender liable, Rav Sama does not. -/
namespace Talmud.RavSamaOnAgencyForTransgression
open Catalog

def paragraph14 : List String := ["רב", "סמא", "אמר", "היכא", "אמרינן", "אין", "שליח", "לדבר", "עבירה", "היכא", "דאי", "בעי", "עביד", "ואי", "בעי", "לא", "עביד", "אבל", "חצר", "דבעל", "כרחיה", "מותיב", "בה", "מיחייב", "שולחו"]
def paragraph15 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "כהן", "דאמר", "ליה", "לישראל", "צא", "וקדש", "לי", "אשה", "גרושה", "אי", "נמי", "איש", "דאמר", "לה", "לאשה", "אקפי", "לי", "קטן"]

def words : List String := paragraph14 ++ paragraph15
abbrev senderLiable (ravinaView agentLiable agentFreeToChoose : Bool) := if ravinaView then !agentLiable else !agentFreeToChoose

def inPassage (p : Person) : Bool :=
  if p = «rav-sama» then decide ((words.drop 0).take 2 = ["רב", "סמא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-sama» = true ∧
     (words.drop 9).take 8 = ["היכא", "דאי", "בעי", "עביד", "ואי", "בעי", "לא", "עביד"]) ∧
    (senderLiable false x true = false ∧ senderLiable false x false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «rav-sama» = true ∧
     (words.drop 29).take 9 = ["כהן", "דאמר", "ליה", "לישראל", "צא", "וקדש", "לי", "אשה", "גרושה"]) ∧
    (senderLiable true false true = true ∧ senderLiable false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavSamaOnAgencyForTransgression
