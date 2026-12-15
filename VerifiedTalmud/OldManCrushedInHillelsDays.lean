import VerifiedTalmud.Catalog
/-! 64b:8. The first flag marks a Passover offering day, the second that it was the one Passover in the days of Hillel. The baraita says no one was ever crushed except at that one Passover, when one old man was crushed. The first flag marks that the old man was crushed, the second that the name refers to that year. They called that Passover “the Passover of the crushed”; no other year bears the name. -/
namespace Talmud.OldManCrushedInHillelsDays
open Catalog

def words : List String := ["תנו", "רבנן", "מעולם", "לא", "נתמעך", "אדם", "בעזרה", "חוץ", "מפסח", "אחד", "שהיה", "בימי", "הלל", "שנתמעך", "בו", "זקן", "אחד", "והיו", "קוראין", "אותו", "פסח", "מעוכין"]

abbrev crushedAt (passover hillelsDays : Bool) : Bool := passover && hillelsDays
abbrev calledCrushed (oldManCrushed thatYear : Bool) : Bool := oldManCrushed && thatYear

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 12).take 1 = ["הלל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «hillel» = true ∧
     (words.drop 7).take 6 = ["חוץ", "מפסח", "אחד", "שהיה", "בימי", "הלל"]) ∧
    (crushedAt p false = false ∧ crushedAt true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (y : Bool) :
    (inPassage «hillel» = true ∧
     (words.drop 17).take 5 = ["והיו", "קוראין", "אותו", "פסח", "מעוכין"]) ∧
    (calledCrushed true y = y ∧ calledCrushed false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.OldManCrushedInHillelsDays
