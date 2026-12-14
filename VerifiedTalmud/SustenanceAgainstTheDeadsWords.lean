import VerifiedTalmud.Catalog
/-! 70a:1–2. The flags mark Rabbi Meir’s view and an instruction about sustenance. Generally one carries out the instructions of the dead. Whatever the father said, his daughters receive all they need, so for sustenance the instruction is not followed. -/
namespace Talmud.SustenanceAgainstTheDeadsWords
open Catalog

def paragraph1 : List String := ["רבי", "מאיר", "היא", "דאמר", "מצוה", "לקיים", "דברי", "המת"]
def paragraph2 : List String := ["אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "הלכתא", "בין", "שאמר", "תנו", "ובין", "שאמר", "אל", "תתנו", "נותנין", "להם", "כל", "צורכם", "הא", "קיימא", "לן", "הלכה", "כרבי", "מאיר", "דאמר", "מצוה", "לקיים", "דברי", "המת", "ה\"מ", "במילי", "אחרניתא", "אבל", "בהא", "מינח", "ניחא", "ליה", "והא", "דאמר", "הכי", "לזרוזינהו", "הוא", "דאתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev followsInstruction (meirView aboutSustenance : Bool) := meirView && !aboutSustenance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["רבי", "מאיר"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 2 = ["רב", "חסדא"]) else
  if p = «mar-ukva» then decide ((words.drop 12).take 2 = ["מר", "עוקבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 4).take 4 = ["מצוה", "לקיים", "דברי", "המת"]) ∧
    (followsInstruction m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 15).take 11 = ["בין", "שאמר", "תנו", "ובין", "שאמר", "אל", "תתנו", "נותנין", "להם", "כל", "צורכם"]) ∧
    (followsInstruction m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SustenanceAgainstTheDeadsWords
