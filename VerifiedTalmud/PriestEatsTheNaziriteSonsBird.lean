import VerifiedTalmud.Catalog
/-! 29a:12–14. The first flag records that the bird is a true offering, as Rabbi Yoḥanan holds; the second that slaughter of a bird is required by Torah law. He holds with Rabbi Yosei son of Rabbi Yehuda that slaughter of a bird is not required by Torah law, so pinching its neck yields no carcass whatever the status of the offering. -/
namespace Talmud.PriestEatsTheNaziriteSonsBird
open Catalog

def paragraph12 : List String := ["בשלמא", "לרבי", "יוחנן", "דאמר", "הלכה", "היא", "בנזיר", "אהכי", "כי", "מיטמא", "מייתי", "קרבן", "ציפרין", "ואכיל", "כהן", "מליקה"]
def paragraph13 : List String := ["אלא", "לרבי", "יוסי", "ברבי", "חנינא", "אמר", "ריש", "לקיש", "הא", "קאכיל", "נבילה"]
def paragraph14 : List String := ["קסבר", "כרבי", "יוסי", "בר'", "יהודה", "דאין", "שחיטה", "לעוף", "מן", "התורה", "וחולין", "בעזרה", "לאו", "דאורייתא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev eatsCarcass (realOffering slaughterByTorah : Bool) := !realOffering && slaughterByTorah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["יוחנן", "דאמר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 18).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 3 = ["ריש", "לקיש", "הא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 27).take 3 = ["קסבר", "כרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 24).take 3 = ["הא", "קאכיל", "נבילה"]) ∧
    (eatsCarcass false true = true ∧ eatsCarcass true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 32).take 5 = ["דאין", "שחיטה", "לעוף", "מן", "התורה"]) ∧
    (eatsCarcass r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PriestEatsTheNaziriteSonsBird
