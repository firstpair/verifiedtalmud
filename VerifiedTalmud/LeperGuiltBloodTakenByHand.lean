import VerifiedTalmud.Catalog
/-! 47b:4–5. The flags mark that its blood is collected by the priest’s hand and that it is also collected in a vessel. The tanna first thought collection was by hand only and left it out; once he saw it needs a vessel too, he taught it. The flags mark that the giving is done with the priest’s own hand and that the taking is. The baraita compares taking to giving: since giving is with the priest’s own hand, so is taking. -/
namespace Talmud.LeperGuiltBloodTakenByHand
open Catalog

def paragraph4 : List String := ["מעיקרא", "סבר", "קיבול", "דמו", "ביד", "הוא", "שייריה", "וכיון", "דלא", "סגי", "ליה", "אלא", "בכלי", "הדר", "תנייה"]
def paragraph5 : List String := ["דתניא", "(ויקרא", "יד,", "ד)", "ולקח", "יכול", "בכלי", "ת\"ל", "ונתן", "מה", "נתינה", "בעצמו", "של", "כהן", "אף", "לקיחה", "בעצמו", "של", "כהן"]

def words : List String := paragraph4 ++ paragraph5
abbrev omitted (byHand alsoVessel : Bool) : Bool := byHand && !alsoVessel
abbrev sameManner (giving taking : Bool) : Bool := giving == taking

theorem textualCase (h v : Bool) :
    ((words.drop 0).take 7 = ["מעיקרא", "סבר", "קיבול", "דמו", "ביד", "הוא", "שייריה"]) ∧
    (omitted h v = true ↔ h = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases v <;> decide

theorem consequence (t : Bool) :
    ((words.drop 24).take 10 = ["מה", "נתינה", "בעצמו", "של", "כהן", "אף", "לקיחה", "בעצמו", "של", "כהן"]) ∧
    (sameManner true t = true → t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LeperGuiltBloodTakenByHand
