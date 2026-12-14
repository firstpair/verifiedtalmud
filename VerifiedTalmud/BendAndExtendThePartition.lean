import VerifiedTalmud.Catalog
/-! 87a:1–2. He carves a hole of four by four handbreadths and draws water through it. The flags mark relying on extending a partition downward and on bending it. Rabbi Yehuda may rely on the first and not on bending. -/
namespace Talmud.BendAndExtendThePartition
open Catalog

def paragraph1 : List String := ["חוקק", "בה", "ד'", "על", "ד'", "וממלא"]
def paragraph2 : List String := ["א\"ל", "אביי", "ודילמא", "לא", "היא", "עד", "כאן", "לא", "קאמר", "רבי", "יהודה", "התם", "אלא", "דאמר", "גוד", "אחית", "מחיצתא", "אבל", "כוף", "וגוד", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayDraw (w l : Nat) : Bool := decide (4 ≤ w) && decide (4 ≤ l)
abbrev relies (lower bend : Bool) : Bool := lower && !bend

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 3 = ["א\"ל", "אביי", "ודילמא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 4 = ["קאמר", "רבי", "יהודה", "התם"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["חוקק", "בה", "ד'", "על", "ד'", "וממלא"]) ∧
    (mayDraw 4 4 = true ∧ mayDraw 3 4 = false ∧ mayDraw 4 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 9 = ["אלא", "דאמר", "גוד", "אחית", "מחיצתא", "אבל", "כוף", "וגוד", "לא"]) ∧
    (relies true false = true ∧ relies l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BendAndExtendThePartition
