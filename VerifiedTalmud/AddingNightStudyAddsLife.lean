import VerifiedTalmud.Catalog
/-! 121b:5. From the fifteenth of Av the nights lengthen; flags: he adds study at night, the date is from that day on. Rav Yosef teaches that his mother will bury him: from the fifteenth of Av, one who does not add study is cut short, and one who adds is not. -/
namespace Talmud.AddingNightStudyAddsLife
open Catalog

def words : List String := ["מכאן", "ואילך", "דמוסיף", "יוסיף", "שאינו", "מוסיף", "יסיף", "מאי", "יסיף", "תני", "רב", "יוסף", "תקבריה", "אמיה"]

abbrev addsLife (addsStudy fromFifteenthAv : Bool) : Bool := addsStudy && fromFifteenthAv
abbrev motherBuries (addsStudy fromFifteenthAv : Bool) : Bool := fromFifteenthAv && !addsStudy

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["מכאן", "ואילך", "דמוסיף", "יוסיף"]) ∧
    (addsLife a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 5 = ["תני", "רב", "יוסף", "תקבריה", "אמיה"]) ∧
    (motherBuries false true = true ∧ motherBuries true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AddingNightStudyAddsLife
