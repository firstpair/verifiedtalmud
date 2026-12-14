import VerifiedTalmud.Catalog
/-! 30a:1–2. The second flag selects Rabbi Yehuda’s view, under which the suspect is barred from everything, even water and salt. With the second flag false, he is barred only from what is tied to his offence. Nuts are tied to it, since he used them to lure the butchers’ children into bringing him the forbidden fat. -/
namespace Talmud.ButcherBarredFromSellingNuts
open Catalog

def paragraph1 : List String := ["תרבא", "דאטמא", "במר", "דכנתא", "קנסיה", "רבא", "לזבוני", "אפי'", "אמגוזי", "אמר", "ליה", "רב", "פפא", "לרבא", "כמאן", "כרבי", "יהודה", "אי", "כרבי", "יהודה", "אפי'", "מים", "ומלח", "נמי"]
def paragraph2 : List String := ["לעולם", "ר'", "שמעון", "ובאיסורא", "דגופיה", "קנסינן", "ליה", "סתם", "דרדקי", "גרו", "באמגוזי", "ואזיל", "ומשבש", "לבני", "טבחי", "וגרי", "להו", "באמגוזי", "ומייתו", "ליה", "תרבא", "דאטמא", "ומזבין", "ליה", "במר", "דכנתא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev barred (relatedToOffence yehudaView : Bool) := relatedToOffence || yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 2 = ["קנסיה", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 11).take 3 = ["רב", "פפא", "לרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 3 = ["כמאן", "כרבי", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 3 = ["מים", "ומלח", "נמי"]) ∧
    (barred r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 4 = ["ובאיסורא", "דגופיה", "קנסינן", "ליה"]) ∧
    (barred r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ButcherBarredFromSellingNuts
