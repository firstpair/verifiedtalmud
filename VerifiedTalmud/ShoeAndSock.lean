import VerifiedTalmud.Catalog
/-! 102a:6–7. The flag says whether a sock. Invalid. -/
namespace Talmud.ShoeAndSock
open Catalog

def paragraph6 : List String := ["ולמ\"ד", "אפי'", "לכתחלה", "והתנן", "חלצה", "במנעל", "חליצתה", "כשרה", "דיעבד", "אין", "לכתחלה", "לא"]
def paragraph7 : List String := ["ה\"ה", "דאפילו", "לכתחלה", "ואיידי", "דבעי", "למיתני", "סיפא", "באנפיליא", "חליצתה", "פסולה", "דאפילו", "דיעבד", "תנא", "נמי", "רישא", "דיעבד"]

def words : List String := paragraph6 ++ paragraph7
abbrev valid4074 (sock : Bool) : Bool := !sock

theorem textualCase  :
    ((words.drop 4).take 4 = ["חלצה", "במנעל", "חליצתה", "כשרה"]) ∧
    (valid4074 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 3 = ["באנפיליא", "חליצתה", "פסולה"]) ∧
    (valid4074 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShoeAndSock
