import VerifiedTalmud.Catalog
/-! 24a:8–10. The number is the length breached in cubits. The dilemma asks whether breaches of one cubit, each fenced in turn, add up past ten. Ḥizkiya asks about holes the size of an olive, each sealed in turn, until together they reach the size of a pomegranate. The numbers count holes and their size in olive-sized units; the example uses three. -/
namespace Talmud.BreachedAndFencedCubitByCubit
open Catalog

def paragraph8 : List String := ["איבעיא", "להו", "פרץ", "אמה", "וגדר", "אמה", "[ופרץ", "אמה", "וגדרה]", "עד", "שהשלימו", "ליותר", "מעשר", "מהו"]
def paragraph9 : List String := ["א\"ל", "לאו", "היינו", "דתנן", "כל", "כלי", "בעלי", "בתים", "שיעורן", "כרמונים"]
def paragraph10 : List String := ["ובעי", "חזקיה", "ניקב", "כמוציא", "זית", "וסתמו", "וחזר", "וניקב", "כמוציא", "זית", "וסתמו", "עד", "שהשלימו", "למוציא", "רמון", "מהו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev exceedsTen (cubits : Nat) : Bool := decide (10 < cubits)
abbrev cumulative (pieces size : Nat) : Nat := pieces * size
abbrev raisedBy : Person := «hizkiyah-b-hiyya»

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 24).take 2 = ["ובעי", "חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 9).take 5 = ["עד", "שהשלימו", "ליותר", "מעשר", "מהו"]) ∧
    (exceedsTen 11 = true ∧ exceedsTen 10 = false ∧ exceedsTen (cumulative 11 1) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 35).take 5 = ["עד", "שהשלימו", "למוציא", "רמון", "מהו"]) ∧
    (raisedBy = «hizkiyah-b-hiyya» ∧ cumulative 3 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreachedAndFencedCubitByCubit
