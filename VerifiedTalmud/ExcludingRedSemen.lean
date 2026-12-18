import VerifiedTalmud.Catalog
/-! 32b:1–2. The flag says whether it is a man. Derived from “and a woman.” -/
namespace Talmud.ExcludingRedSemen
open Catalog

def paragraph1 : List String := ["למעוטי", "איש", "מאודם"]
def paragraph2 : List String := ["והא", "דתניא", "אשה", "אין", "לי", "אלא", "אשה", "בת", "י'", "ימים", "לזיבה", "מנין", "ת\"ל", "ואשה", "למה", "לי", "ליגמר", "מנדה"]

def words : List String := paragraph1 ++ paragraph2
abbrev impure3160 (man : Bool) : Bool := !man

theorem textualCase  :
    ((words.drop 0).take 3 = ["למעוטי", "איש", "מאודם"]) ∧
    (impure3160 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 10 = ["אשה", "אין", "לי", "אלא", "אשה", "בת", "י'", "ימים", "לזיבה", "מנין"]) ∧
    (impure3160 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExcludingRedSemen
