import VerifiedTalmud.Catalog
/-! 33a:7–8. The flags record a black ox and the days of Nisan. A true flag denotes the arod and a false flag the man it bit. -/
namespace Talmud.BlackOxAndArod
open Catalog

def paragraph7 : List String := ["תנא", "משמיה", "דר'", "מאיר", "ריש", "תורא", "בדקולא", "סליק", "לאגרא", "ושדי", "דרגא", "מתותך", "אמר", "שמואל", "הני", "מילי", "בשור", "שחור", "וביומי", "ניסן", "מפני", "שהשטן", "מרקד", "לו", "בין", "קרניו"]
def paragraph8 : List String := ["ת\"ר", "מעשה", "במקום", "אחד", "שהיה", "ערוד", "והיה", "מזיק", "את", "הבריות", "באו", "והודיעו", "לו", "לר'", "חנינא", "בן", "דוסא", "אמר", "להם", "הראו", "לי", "את", "חורו", "הראוהו", "את", "חורו", "נתן", "עקבו", "על", "פי", "החור", "יצא", "ונשכו", "ומת", "אותו", "ערוד"]

def words : List String := paragraph7 ++ paragraph8
abbrev danger (black nisan : Bool) := black && nisan
abbrev dies (isArod : Bool) := isArod

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["מאיר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["שמואל"]) else
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 40).take 3 = ["חנינא", "בן", "דוסא"]) else
  false

theorem textualCase (b n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 16).take 4 = ["בשור", "שחור", "וביומי", "ניסן"]) ∧
    (danger b n = true ↔ b = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 57).take 5 = ["יצא", "ונשכו", "ומת", "אותו", "ערוד"]) ∧
    (dies s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BlackOxAndArod
