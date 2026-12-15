import VerifiedTalmud.Catalog
/-! 51a:20–21. The first flag marks one Tanna for the whole baraita, the second the style “if it were not stated”; Rabba reads it with both. It adds oil, since the griddle already implies oil; the second flag marks that implication. -/
namespace Talmud.RabbaWholeBaraitaOneTanna
open Catalog

def paragraph20 : List String := ["רבה", "אמר", "כולה", "ר\"ש", "[ואילו", "לא", "נאמר", "קאמר]"]
def paragraph21 : List String := ["וה\"ק", "בשמן", "להוסיף", "לה", "שמן", "דאי", "לקבוע", "לה", "שמן", "לא", "צריך", "כיון", "דכתיב", "בה", "על", "מחבת", "כמחבת", "דמיא", "ועד", "שלא", "יאמר", "בשמן", "יש", "לי", "בדין"]

def words : List String := paragraph20 ++ paragraph21
abbrev wholeBaraita (oneTanna ifNotStated : Bool) : Bool := oneTanna && ifNotStated
abbrev verseAdds (withTheOil griddleImpliesOil : Bool) : Bool := withTheOil && griddleImpliesOil

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 3 = ["רבה", "אמר", "כולה"]) ∧
    (wholeBaraita true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 9).take 4 = ["בשמן", "להוסיף", "לה", "שמן"]) ∧
    (verseAdds w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RabbaWholeBaraitaOneTanna
