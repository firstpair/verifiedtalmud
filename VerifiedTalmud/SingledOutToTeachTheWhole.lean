import VerifiedTalmud.Catalog
/-! 2b:21. The first flag marks inclusion in the generalization, the second that it was singled out to teach. With both it teaches about the entire generalization; the Gemara asks whether Rav Beivai bar Abaye rejects this baraita. The first flag marks inclusion in the generalization; once it is singled out, the baraita says it does not teach about itself alone. -/
namespace Talmud.SingledOutToTeachTheWhole
open Catalog

def words : List String := ["ולרב", "ביבי", "בר", "אביי", "מי", "לית", "ליה", "הדא", "דתניא", "כל", "דבר", "שהיה", "בכלל", "ויצא", "מן", "הכלל", "ללמד", "לא", "ללמד", "על", "עצמו", "יצא", "אלא", "ללמד", "על", "הכלל", "כולו", "יצא"]

abbrev teachesWhole (inGeneral singledOut : Bool) : Bool := inGeneral && singledOut
abbrev onlyItself (inGeneral singledOut : Bool) : Bool := !(inGeneral && singledOut)

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 0).take 4 = ["ולרב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 23).take 5 = ["ללמד", "על", "הכלל", "כולו", "יצא"]) ∧
    (teachesWhole true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 17).take 5 = ["לא", "ללמד", "על", "עצמו", "יצא"]) ∧
    (onlyItself g true = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SingledOutToTeachTheWhole
