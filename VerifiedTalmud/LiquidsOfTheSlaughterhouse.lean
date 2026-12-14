import VerifiedTalmud.Catalog
/-! 36b:11–12. A true flag marks a liquid of the Temple slaughterhouse. A true flag means the water was still moist on the cow at slaughter. -/
namespace Talmud.LiquidsOfTheSlaughterhouse
open Catalog

def paragraph11 : List String := ["אלא", "דאיתכשר", "במשקי", "בית", "מטבחיא", "והא", "א\"ר", "יוסי", "ברבי", "חנינא", "משקי", "בית", "מטבחיא", "לא", "דיין", "שהן", "דכן", "אלא", "שאין", "מכשירין", "וכי", "תימא", "תרגמא", "אדם", "והא", "משקי", "קאמר", "אלא", "לאו", "דאתכשר", "בחבת", "הקדש"]
def paragraph12 : List String := ["ודלמא", "כדרב", "יהודה", "אמר", "שמואל", "דאמר", "רב", "יהודה", "אמר", "שמואל", "כגון", "שהיתה", "לו", "פרה", "של", "זבחי", "שלמים", "והעבירה", "בנחל", "שחטה", "ועדיין", "משקה", "טופח", "עליה"]

def words : List String := paragraph11 ++ paragraph12
abbrev renders (slaughterhouseLiquid : Bool) := !slaughterhouseLiquid
abbrev stillWet (moist : Bool) := moist

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 7).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 37).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 40).take 3 = ["אמר", "שמואל", "כגון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 7 = ["לא", "דיין", "שהן", "דכן", "אלא", "שאין", "מכשירין"]) ∧
    (renders s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 43).take 8 = ["שהיתה", "לו", "פרה", "של", "זבחי", "שלמים", "והעבירה", "בנחל"]) ∧
    (stillWet m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LiquidsOfTheSlaughterhouse
