import VerifiedTalmud.Catalog
/-! 42b:11–13. The first flag marks a decree that guards one place against itself, the second marks the stricter view of Rabbi Yehoshua and Rabbi Akiva. For the lenient pair a pen and a field are two places. Carrying and walking happen in one place, and one may be drawn after his object. With one place the decree holds on either view. -/
namespace Talmud.PenFieldAndCarrying
open Catalog

def paragraph11 : List String := ["ור'", "יהושע", "ור'", "עקיבא", "דאומרים", "אין", "לו", "אלא", "ארבע", "אמות", "דגזרי", "הילוך", "דיר", "וסהר", "אטו", "הילוך", "דבקעה", "ומדהילוך", "אטו", "הילוך", "גזרי", "טלטול", "אטו", "הילוך", "נמי", "גזרי"]
def paragraph12 : List String := ["ממאי", "דילמא", "כי", "לא", "גזרי", "רבן", "גמליאל", "ורבי", "אלעזר", "בן", "עזריה", "הילוך", "סהר", "ודיר", "אטו", "הילוך", "בקעה", "הני", "מילי", "התם", "דשני", "מקומות", "הן"]
def paragraph13 : List String := ["אבל", "טלטול", "אטו", "הילוך", "דמקום", "אחד", "הוא", "ה\"נ", "דגזרי", "גזירה", "שמא", "ימשך", "אחר", "חפצו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev decreed (onePlace strictView : Bool) := onePlace || strictView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 1 = ["יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 3).take 1 = ["עקיבא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 32).take 1 = ["גמליאל"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 34).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 46).take 3 = ["דשני", "מקומות", "הן"]) ∧
    (decreed p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 58).take 5 = ["גזירה", "שמא", "ימשך", "אחר", "חפצו"]) ∧
    (decreed true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PenFieldAndCarrying
