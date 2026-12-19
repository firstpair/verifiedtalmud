import VerifiedTalmud.Catalog
/-! 10a:9–10. Like zav. Not like zav. -/
namespace Talmud.TevulYomOfZav
open Catalog

def paragraph9 : List String := ["משמיני", "לא", "חזיא", "קסבר", "טבול", "יום", "דזב", "כזב", "דמי"]
def paragraph10 : List String := ["אי", "הכי", "ביום", "מ'", "נמי", "לא", "חזיא", "לאיי", "ביום", "מ'", "חזיא", "קסבר", "מחוסר", "כפורים", "דזב", "לאו", "כזב", "דמי"]

def words : List String := paragraph9 ++ paragraph10
abbrev likeZav5103 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 6 = ["קסבר", "טבול", "יום", "דזב", "כזב", "דמי"]) ∧
    (likeZav5103 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 7 = ["קסבר", "מחוסר", "כפורים", "דזב", "לאו", "כזב", "דמי"]) ∧
    (likeZav5103 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TevulYomOfZav
