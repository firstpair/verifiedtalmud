import VerifiedTalmud.Catalog
/-! 20b:7–8. The first flag marks that he acted, the second that he assisted. One who does nothing is like a man eating dates in a sieve; Rav Ḥisda assigns the baraita to Rabbi Yehuda, who flogs for a prohibition without an act. Rava: he rounds his own head, so he acts; Rav Ashi: he assists. Either act suffices. -/
namespace Talmud.RoundingTheHeadOrAssisting
open Catalog

def paragraph7 : List String := ["תני", "תנא", "קמיה", "דרב", "חסדא", "אחד", "המקיף", "ואחד", "הניקף", "לוקה", "אמר", "ליה", "מאן", "דאכיל", "תמרי", "בארבילא", "לקי", "דאמר", "לך", "מני", "רבי", "יהודה", "היא", "דאמר", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו"]
def paragraph8 : List String := ["רבא", "אומר", "במקיף", "לעצמו", "ודברי", "הכל", "רב", "אשי", "אומר", "במסייע", "ודברי", "הכל:"]

def words : List String := paragraph7 ++ paragraph8
abbrev flogged (didAct assisted : Bool) : Bool := didAct || assisted

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 3 = ["קמיה", "דרב", "חסדא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 3 = ["מני", "רבי", "יהודה"]) else
  if p = «rava» then decide ((words.drop 30).take 3 = ["רבא", "אומר", "במקיף"]) else
  if p = «rav-ashi» then decide ((words.drop 36).take 4 = ["רב", "אשי", "אומר", "במסייע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 5 = ["מאן", "דאכיל", "תמרי", "בארבילא", "לקי"]) ∧
    (flogged false false = false ∧ flogged true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 3 = ["במסייע", "ודברי", "הכל:"]) ∧
    (flogged d true = true ∧ (flogged d a = false ↔ d = false ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.RoundingTheHeadOrAssisting
