import VerifiedTalmud.Catalog
/-! 12b:13–14. The astrologers saw only that water would be involved. The two flags are the river decree and the waters of Meribah. Multiply out the Hebrew numeral six hundred thousand. -/
namespace Talmud.PharaohAstrologersWater
open Catalog

def paragraph13 : List String := ["ראו", "שמושיען", "של", "ישראל", "במים", "הוא", "לוקה", "עמדו", "וגזרו", "כל", "הבן", "הילוד", "היאורה", "תשליכוהו", "כיון", "דשדיוה", "למשה", "אמרו", "תו", "לא", "חזינן", "כי", "ההוא", "סימנא", "בטלו", "לגזירתייהו", "והם", "אינן", "יודעין", "שעל", "מי", "מריבה", "הוא", "לוקה"]
def paragraph14 : List String := ["והיינו", "דאמר", "רבי", "חמא", "ברבי", "חנינא", "מאי", "דכתיב", "(במדבר", "כ,", "יג)", "המה", "מי", "מריבה", "אשר", "רבו", "המה", "שראו", "איצטגניני", "פרעה", "וטעו", "והיינו", "דקאמר", "משה", "(במדבר", "יא,", "כא)", "שש", "מאות", "אלף", "רגלי", "וגו'", "אמר", "להן", "משה", "לישראל", "בשבילי", "נצלתם", "כולכם"]

def words : List String := paragraph13 ++ paragraph14
abbrev byWater (river meribah : Bool) := river || meribah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 37).take 3 = ["חמא", "ברבי", "חנינא"]) else
  if p = «moses» then decide ((words.drop 16).take 1 = ["למשה"]) else
  if p = «pharaoh» then decide ((words.drop 53).take 1 = ["פרעה"]) else
  false

theorem textualCase (n m : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «moses» = true ∧
     inPassage «pharaoh» = true ∧
     (words.drop 1).take 6 = ["שמושיען", "של", "ישראל", "במים", "הוא", "לוקה"] ∧
     (words.drop 29).take 5 = ["שעל", "מי", "מריבה", "הוא", "לוקה"]) ∧
    ((byWater n m = true ∧ n = false) → m = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases m <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «moses» = true ∧
     inPassage «pharaoh» = true ∧
     (words.drop 61).take 4 = ["שש", "מאות", "אלף", "רגלי"]) ∧
    (n = 6 * 100 * 1000 → n = 600000) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PharaohAstrologersWater
