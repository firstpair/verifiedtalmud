import VerifiedTalmud.Catalog
/-! 54b:15–16. m counts the anonymous mishnayot following Rabbi Meir and y those following Rabbi Yehuda. The first flag marks that the Beḥirta, tractate Eduyot, agrees with Rabbi Meir and the second that Rabbi Yehuda has more anonymous mishnayot. Agreement in the Beḥirta outweighs the count. -/
namespace Talmud.BehirtaDecidesForRabbiMeir
open Catalog

def paragraph15 : List String := ["לעולם", "ר'", "יהודה", "והכא", "חד", "סתמא", "והכא", "תרי", "סתמי"]
def paragraph16 : List String := ["ואי", "סתמא", "דוקא", "מה", "לי", "חד", "סתמא", "מה", "לי", "תרי", "סתמי", "אמר", "רב", "נחמן", "בר", "יצחק", "הלכה", "כר'", "מאיר", "הואיל", "ותנן", "בבחירתא", "כוותיה"]

def words : List String := paragraph15 ++ paragraph16
abbrev halakhaMeir (behirtaAgrees yehudaMoreAnonymous : Bool) := behirtaAgrees || !yehudaMoreAnonymous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 21).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-meir» then decide ((words.drop 27).take 1 = ["מאיר"]) else
  false

theorem textualCase (m y : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 6 = ["והכא", "חד", "סתמא", "והכא", "תרי", "סתמי"]) ∧
    (m = 1 → y = 2 → m < y) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 7 = ["הלכה", "כר'", "מאיר", "הואיל", "ותנן", "בבחירתא", "כוותיה"]) ∧
    (halakhaMeir true y = true ∧ (halakhaMeir false y = true ↔ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.BehirtaDecidesForRabbiMeir
