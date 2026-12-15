import VerifiedTalmud.Catalog
/-! 25b:7–9. The flag marks the view that a reservation holds, so the fetus is separate from its mother. In the first baraita it is eaten only by male priests, for one day, within the curtains, like its mother. In the other baraita it is eaten by anyone, anywhere, at any time, since the reservation of the fetus holds and it is not sacred. -/
namespace Talmud.LiveFetusInASinOffering
open Catalog

def paragraph7 : List String := ["אלא", "ודאי", "לימא", "כי", "הני", "תנאי", "דתניא", "השוחט", "את", "החטאת", "ומצא", "בה", "בן", "ד'", "חי", "תני", "חדא", "אין", "נאכלת", "אלא", "לזכרי", "כהונה", "ואינה", "נאכלת", "אלא", "ליום", "אחד", "ואינה", "נאכלת", "אלא", "לפנים", "מן", "הקלעים"]
def paragraph8 : List String := ["ותניא", "אידך", "נאכלת", "לכל", "אדם", "ונאכלת", "בכל", "מקום", "ונאכלת", "לעולם"]
def paragraph9 : List String := ["מאי", "לאו", "תנאי", "דת\"ק", "סבר", "שיירו", "אינו", "משוייר", "ומר", "סבר", "שיירו", "משויר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev fetusRestricted (reservationHolds : Bool) : Bool := !reservationHolds

theorem textualCase  :
    ((words.drop 17).take 5 = ["אין", "נאכלת", "אלא", "לזכרי", "כהונה"]) ∧
    (fetusRestricted false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 5 = ["ותניא", "אידך", "נאכלת", "לכל", "אדם"]) ∧
    (fetusRestricted true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiveFetusInASinOffering
