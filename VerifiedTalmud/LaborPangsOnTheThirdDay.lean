import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36b:10–11. The flags mark labor pains on her third day and rest for the whole day. Pains on the third day suffice even if the rest of the day was quiet. The flags mark the general clause and Hananya’s ruling. The clause serves to include Hananya’s view. -/
namespace Talmud.LaborPangsOnTheThirdDay
open Catalog

def paragraph10 : List String := ["חנניא", "בן", "אחי", "ר'", "יהושע", "אומר", "כל", "שחל", "קישויה", "בשלישי", "שלה", "אפילו", "כל", "היום", "כולו", "בשופי", "אין", "זו", "יולדת", "בזוב"]
def paragraph11 : List String := ["כללו", "של", "דבר", "לאתויי", "מאי", "לאתויי", "דחנניא"]

def words : List String := paragraph10 ++ paragraph11
abbrev notZava (pangOnThird restedAllDay : Bool) : Bool := pangOnThird
abbrev principleAdds (generalClause hananyaRuling : Bool) : Bool := generalClause && hananyaRuling

def inPassage (p : Person) : Bool :=
  if p = «hananyah-nephew-of-rabbi-yehoshua» then decide ((words.drop 0).take 5 = ["חנניא", "בן", "אחי", "ר'", "יהושע"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 4 = ["בן", "אחי", "ר'", "יהושע"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 10 = ["כל", "שחל", "קישויה", "בשלישי", "שלה", "אפילו", "כל", "היום", "כולו", "בשופי"]) ∧
    (notZava true r = true ∧ notZava false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 20).take 7 = ["כללו", "של", "דבר", "לאתויי", "מאי", "לאתויי", "דחנניא"]) ∧
    (principleAdds true true = true ∧ principleAdds false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LaborPangsOnTheThirdDay
