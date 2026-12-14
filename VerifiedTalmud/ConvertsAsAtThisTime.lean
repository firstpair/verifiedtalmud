import VerifiedTalmud.Catalog
/-! 24b:5–6. The first flag marks the literal reading and the second marks that he cited converts of earlier generations, which rules the literal reading out. The first flag marks conversion for an ulterior motive, such as marriage; the second marks following the ruling that all of them are converts. -/
namespace Talmud.ConvertsAsAtThisTime
open Catalog

def paragraph5 : List String := ["בזמן", "הזה", "ס\"ד", "אלא", "אימא", "כבזמן", "הזה"]
def paragraph6 : List String := ["הא", "איתמר", "עלה", "א\"ר", "יצחק", "בר", "שמואל", "בר", "מרתא", "משמיה", "דרב", "הלכה", "כדברי", "האומר", "כולם", "גרים", "הם"]

def words : List String := paragraph5 ++ paragraph6
abbrev consistent (literal citesPastConverts : Bool) := !(literal && citesPastConverts)
abbrev validConvert (otherMotive followsRav : Bool) := followsRav || !otherMotive

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 11).take 5 = ["יצחק", "בר", "שמואל", "בר", "מרתא"]) else
  if p = «rav» then decide ((words.drop 16).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["בזמן", "הזה", "ס\"ד", "אלא", "אימא", "כבזמן", "הזה"]) ∧
    (consistent l true = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 6 = ["הלכה", "כדברי", "האומר", "כולם", "גרים", "הם"]) ∧
    (validConvert true r = r ∧ validConvert false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ConvertsAsAtThisTime
