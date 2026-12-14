import VerifiedTalmud.Catalog
/-! 21b:10–12. Ben Azzai derives it from the adjacent verse, Rabbi Yehuda from the medium and the wizard. He rejects the juxtaposition and relies on the analogy alone. -/
namespace Talmud.SorceressByJuxtaposition
open Catalog

def paragraph10 : List String := ["ובכל", "התורה", "כולה", "מנא", "לן", "דלא", "דריש", "דתניא", "בן", "עזאי", "אומר", "נאמר", "(שמות", "כב,", "יז)", "מכשפה", "לא", "תחיה", "ונאמר", "כל", "שוכב", "עם", "בהמה", "מות", "יומת", "סמכו", "ענין", "לו", "לומר", "מה", "שוכב", "עם", "בהמה", "בסקילה", "אף", "מכשפה", "נמי", "בסקילה"]
def paragraph11 : List String := ["אמר", "ליה", "ר'", "יהודה", "וכי", "מפני", "שסמכו", "ענין", "לו", "נוציא", "לזה", "לסקילה", "אלא", "אוב", "וידעוני", "בכלל", "כל", "המכשפים", "היו", "ולמה", "יצאו", "להקיש", "להן", "ולומר", "לך", "מה", "אוב", "וידעוני", "בסקילה", "אף", "מכשפה", "בסקילה"]
def paragraph12 : List String := ["ובמשנה", "תורה", "מנא", "לן", "דדריש", "דתניא", "רבי", "אליעזר", "אומר", "נושא", "אדם", "אנוסת", "אביו", "ומפותת", "אביו", "אנוסת", "בנו", "ומפותת", "בנו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev stoned (byJuxtaposition byAnalogy : Bool) := byJuxtaposition || byAnalogy

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 8).take 3 = ["בן", "עזאי", "אומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 41).take 4 = ["יהודה", "וכי", "מפני", "שסמכו"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 75).take 4 = ["דתניא", "רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (j a : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 29).take 9 = ["מה", "שוכב", "עם", "בהמה", "בסקילה", "אף", "מכשפה", "נמי", "בסקילה"]) ∧
    (stoned j a = false ↔ j = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 63).take 7 = ["מה", "אוב", "וידעוני", "בסקילה", "אף", "מכשפה", "בסקילה"]) ∧
    (stoned false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SorceressByJuxtaposition
