import VerifiedTalmud.Catalog
/-! 17b:1–2. Like a zav. Dispute. -/
namespace Talmud.ZavLackingAtonement
open Catalog

def paragraph1 : List String := ["קסבר", "מחוסר", "כפורים", "דזב", "כזב", "דמי"]
def paragraph2 : List String := ["ומחוסר", "כפורים", "דזב", "כזב", "דמי", "תנאי", "היא", "דתניא", "שרפה", "אונן", "ומחוסר", "כפורים", "כשרה", "יוסף", "הבבלי", "אומר", "אונן", "כשרה", "מחוסר", "כפורים", "פסולה", "מאי", "לאו", "בהא", "קמיפלגי", "מר", "סבר", "מחוסר", "כפורים", "דזב", "כזב", "דמי", "ומר", "סבר", "לאו", "כזב", "דמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev likeZav4816 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["קסבר", "מחוסר", "כפורים", "דזב", "כזב", "דמי"]) ∧
    (likeZav4816 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 2 = ["תנאי", "היא"]) ∧
    (likeZav4816 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavLackingAtonement
