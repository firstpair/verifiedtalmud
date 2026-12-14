import VerifiedTalmud.Catalog
/-! 114a:17–19. View 1 is Ulla’s, view 2 Rabba’s. The flag marks a case where the owners’ despair is known. He reads the Mishnah as saying that owners of stolen goods have no true despair, so under view 2 the dispute stands even where despair is known. -/
namespace Talmud.DespairKnownOrUnspecified
open Catalog

def paragraph17 : List String := ["אמר", "עולא", "מחלוקת", "בסתם", "אבל", "בידוע", "דברי", "הכל", "יאוש", "קני", "רבה", "אמר", "בידוע", "נמי", "מחלוקת"]
def paragraph18 : List String := ["א\"ל", "אביי", "לרבה", "לא", "תיפלוג", "עליה", "דעולא", "דתנן", "במתני'", "כוותיה", "לפי", "שלא", "נתייאשו", "הבעלים", "טעמא", "דלא", "נתייאשו", "הבעלים", "אבל", "נתייאשו", "הבעלים", "הרי", "אלו", "שלו"]
def paragraph19 : List String := ["אמר", "ליה", "אנן", "לפי", "שאין", "יאוש", "לבעלים", "מתנינן", "לה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev disputed (view : Nat) (despairKnown : Bool) := !despairKnown || decide (view = 2)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 16).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 8 = ["מחלוקת", "בסתם", "אבל", "בידוע", "דברי", "הכל", "יאוש", "קני"]) ∧
    (disputed 1 true = false ∧ disputed 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 7 = ["אנן", "לפי", "שאין", "יאוש", "לבעלים", "מתנינן", "לה"]) ∧
    (disputed 2 k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.DespairKnownOrUnspecified
