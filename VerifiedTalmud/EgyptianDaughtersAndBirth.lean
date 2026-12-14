import VerifiedTalmud.Catalog
/-! 77b:22–23. The first flag selects Rabbi Yehuda’s view, the second says the child is a daughter. Rabbi Shimon bars only sons (“sons and not daughters”); Rabbi Yehuda holds that the verse ties the prohibition to birth, so daughters are barred as well. Sons are barred on both views. Since a congregation of converts is called a congregation, Rabbi Yehuda would contradict himself unless the prohibition depended on birth. The first flag says the prohibition depends on birth, the second that converts count as a congregation. -/
namespace Talmud.EgyptianDaughtersAndBirth
open Catalog

def paragraph22 : List String := ["ת\"ר", "בנים", "ולא", "בנות", "דברי", "ר\"ש", "אמר", "ר'", "יהודה", "הרי", "הוא", "אומר", "(דברים", "כג,", "ט)", "בנים", "אשר", "יולדו", "להם", "דור", "שלישי", "הכתוב", "תלאן", "בלידה"]
def paragraph23 : List String := ["א\"ר", "יוחנן", "אי", "לאו", "דאמר", "ר'", "יהודה", "הכתוב", "תלאן", "בלידה", "לא", "מצא", "ידיו", "ורגליו", "בבית", "המדרש", "כיון", "דאמר", "מר", "קהל", "גרים", "איקרי", "קהל"]

def words : List String := paragraph22 ++ paragraph23
abbrev barredEgyptian (yehudaView daughter : Bool) : Bool := !daughter || yehudaView
abbrev caughtInContradiction (dependsOnBirth convertsAreCongregation : Bool) : Bool := convertsAreCongregation && !dependsOnBirth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 4 = ["אמר", "ר'", "יהודה", "הרי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 3 = ["יוחנן", "אי", "לאו"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 3 = ["הכתוב", "תלאן", "בלידה"]) ∧
    (barredEgyptian false true = false ∧ barredEgyptian true true = true ∧ barredEgyptian y false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 14 = ["אי", "לאו", "דאמר", "ר'", "יהודה", "הכתוב", "תלאן", "בלידה", "לא", "מצא", "ידיו", "ורגליו", "בבית", "המדרש"]) ∧
    (caughtInContradiction false true = true ∧ caughtInContradiction true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EgyptianDaughtersAndBirth
