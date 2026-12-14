import VerifiedTalmud.Catalog
/-! 10a:9. From “he went shefi” Balaam was lame in one leg, leaving one sound leg. From “shefifon on the path” Samson was lame in both legs, leaving none sound. -/
namespace Talmud.BalaamAndSamsonLame
open Catalog

def words : List String := ["וא\"ר", "יוחנן", "בלעם", "חיגר", "ברגלו", "אחת", "היה", "שנאמר", "(במדבר", "כג,", "ג)", "וילך", "שפי", "שמשון", "חיגר", "בשתי", "רגליו", "היה", "שנאמר", "(בראשית", "מט,", "יז)", "שפיפן", "עלי", "ארח"]

abbrev lameLegs (isSamson : Bool) : Nat := if isSamson then 2 else 1
abbrev soundLegs (isSamson : Bool) : Nat := 2 - lameLegs isSamson

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["וא\"ר", "יוחנן"]) else
  if p = «balaam» then decide ((words.drop 2).take 1 = ["בלעם"]) else
  if p = «samson» then decide ((words.drop 13).take 1 = ["שמשון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «balaam» = true ∧
     inPassage «samson» = true ∧
     (words.drop 2).take 5 = ["בלעם", "חיגר", "ברגלו", "אחת", "היה"]) ∧
    (lameLegs false = 1 ∧ soundLegs false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «balaam» = true ∧
     inPassage «samson» = true ∧
     (words.drop 13).take 5 = ["שמשון", "חיגר", "בשתי", "רגליו", "היה"]) ∧
    (lameLegs true = 2 ∧ soundLegs true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BalaamAndSamsonLame
