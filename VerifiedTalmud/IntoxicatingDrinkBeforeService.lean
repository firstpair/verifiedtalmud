import VerifiedTalmud.Catalog
/-! 13b:11–12. The first flag marks Rabbi Yehuda’s view, the second wine, the third a drink that intoxicates. The first Tanna learns “strong drink” from the nazirite: wine only. He does not learn from the nazirite, so any intoxicating drink is forbidden. The third Tanna is written ר' אליעזר here, while the English reads Rabbi Elazar; he is not named. Rabbi Yehuda is the Tanna of the mishna. -/
namespace Talmud.IntoxicatingDrinkBeforeService
open Catalog

def paragraph11 : List String := ["במאי", "פליגי", "תנא", "קמא", "סבר", "גמרינן", "(במדבר", "ו,", "ג)", "שכר", "שכר", "מנזיר"]
def paragraph12 : List String := ["ור'", "יהודה", "לא", "יליף", "שכר", "שכר", "מנזיר", "ור'", "אליעזר", "סבר", "מאי", "שכר", "מידי", "דהוא", "משכר"]

def words : List String := paragraph11 ++ paragraph12
abbrev barred (byYehuda wine intoxicates : Bool) : Bool := if byYehuda then intoxicates else wine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["ור'", "יהודה"]) else
  false

theorem textualCase (w i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 3 = ["שכר", "שכר", "מנזיר"]) ∧
    (barred false w i = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

theorem consequence (w i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 4 = ["ור'", "יהודה", "לא", "יליף"]) ∧
    (barred true w i = i) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

end Talmud.IntoxicatingDrinkBeforeService
