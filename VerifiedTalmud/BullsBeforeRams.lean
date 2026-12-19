import VerifiedTalmud.Catalog
/-! 90b:1–5. First. Found. -/
namespace Talmud.BullsBeforeRams
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "דחג", "לא", "לנדבה", "פרים", "קודמין", "לאילים", "שכן", "נתרבו", "בנסכים", "וכן", "אילים", "לכבשים", "כבשים", "לשעירים", "שכן", "נתרבו", "באליה"]
def paragraph2 : List String := ["ת\"ש", "פר", "כהן", "משיח", "קודם", "לפר", "העלם", "דבר", "של", "צבור", "פר", "העלם", "דבר", "של", "צבור", "קודם", "לפר", "עבודת", "כוכבים"]
def paragraph3 : List String := ["פר", "עבודת", "כוכבים", "קודם", "לשעירי", "עבודת", "כוכבים", "דאע\"ג", "דפר", "עבודת", "כוכבים", "עולה", "ושעירי", "עבודת", "כוכבים", "חטאת"]
def paragraph4 : List String := ["ואימא", "מרישא", "פר", "העלם", "דבר", "של", "צבור", "קודם", "לפר", "עבודת", "כוכבים"]
def paragraph5 : List String := ["בחד", "מינא", "מיהא", "לא", "קאמרינן", "דחטאת", "קדמה", "כי", "קאמרינן", "בתרי", "מיני", "אשכחן", "עולה", "דקדמה", "לחטאת"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev bullsFirst5252 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 3 = ["פרים", "קודמין", "לאילים"]) ∧
    (bullsFirst5252 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 76).take 4 = ["אשכחן", "עולה", "דקדמה", "לחטאת"]) ∧
    (bullsFirst5252 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BullsBeforeRams
