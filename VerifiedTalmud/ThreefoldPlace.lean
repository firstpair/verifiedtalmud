import VerifiedTalmud.Catalog
/-! 36a:14–15. Count blood, meat and sacrificial portions. The flags mark slaughter in the south and blood brought inside. -/
namespace Talmud.ThreefoldPlace
open Catalog

def paragraph14 : List String := ["קסבר", "רבי", "יהודה", "בעינן", "מקום", "שיהא", "משולש", "בדם", "בבשר", "ובאימורין"]
def paragraph15 : List String := ["ומי", "אית", "ליה", "לרבי", "יהודה", "האי", "סברא", "והתניא", "רבי", "יהודה", "אומר", "(דברים", "יז,", "א)", "דבר", "רע", "ריבה", "כאן", "חטאת", "ששחטה", "בדרום", "וחטאת", "שנכנס", "דמה", "לפנים", "פסולה"]

def words : List String := paragraph14 ++ paragraph15
abbrev valid (slaughteredSouth bloodInside : Bool) := !slaughteredSouth && !bloodInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (b f e : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 4 = ["משולש", "בדם", "בבשר", "ובאימורין"]) ∧
    (b = 1 → f = 1 → e = 1 → b + f + e = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 8 = ["חטאת", "ששחטה", "בדרום", "וחטאת", "שנכנס", "דמה", "לפנים", "פסולה"]) ∧
    (valid s i = false ↔ s = true ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.ThreefoldPlace
