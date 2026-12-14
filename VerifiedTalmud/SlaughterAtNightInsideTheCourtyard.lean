import VerifiedTalmud.Catalog
/-! 111b:10–11. The flags mark the view of Rabbi Shimon, slaughter inside the courtyard, and a bird offering. On the first tanna’s view slaughter inside at night exempts one who then offers outside, while slaughter outside leaves him liable. Whatever brings liability when done outside brings it when the like is done inside, except a bird slaughtered inside. Rabbi Shimon is not linked here because he is named only by an abbreviation. -/
namespace Talmud.SlaughterAtNightInsideTheCourtyard
open Catalog

def paragraph10 : List String := ["אמר", "זעירי", "שחיטת", "בהמה", "בלילה", "איכא", "בינייהו", "והכי", "קאמר", "[וכן]", "השוחט", "בהמה", "בפנים", "בלילה", "והעלה", "בחוץ", "פטור", "שחט", "בחוץ", "בלילה", "והעלה", "בחוץ", "חייב"]
def paragraph11 : List String := ["ר\"ש", "אומר", "כל", "שחייבין", "עליו", "בחוץ", "חייבין", "על", "כיוצא", "בו", "בפנים", "והעלה", "בחוץ", "חוץ", "מן", "השוחט", "עוף", "בפנים", "והעלה", "בחוץ"]

def words : List String := paragraph10 ++ paragraph11
abbrev liable (followsShimon slaughteredInside isBird : Bool) := !slaughteredInside || (followsShimon && !isBird)

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 1).take 1 = ["זעירי"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «zeiri» = true ∧
     (words.drop 10).take 7 = ["השוחט", "בהמה", "בפנים", "בלילה", "והעלה", "בחוץ", "פטור"]) ∧
    (liable false true b = false ∧ liable s false b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «zeiri» = true ∧
     (words.drop 36).take 7 = ["חוץ", "מן", "השוחט", "עוף", "בפנים", "והעלה", "בחוץ"]) ∧
    (liable true true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SlaughterAtNightInsideTheCourtyard
