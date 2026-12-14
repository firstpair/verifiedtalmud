import VerifiedTalmud.Catalog
/-! 55a:6–7. One upward is stated and seven downward are derived. It is set equal to the bull’s. -/
namespace Talmud.SprinklingsOfTheGoat
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "והזה", "אותו", "על", "הכפורת", "ולפני", "הכפורת", "למדנו", "כמה", "למעלה", "בשעיר", "אחת", "למטה", "בשעיר", "איני", "יודע", "כמה"]
def paragraph7 : List String := ["הריני", "דן", "נאמרו", "דמים", "למטה", "בפר", "ונאמרו", "דמים", "למטה", "בשעיר", "מה", "למטה", "בפר", "שבע", "אף", "למטה", "בשעיר", "שבע"]

def words : List String := paragraph6 ++ paragraph7


theorem textualCase (u d : Nat) :
    ((words.drop 10).take 3 = ["למעלה", "בשעיר", "אחת"]) ∧
    (u = 1 → d = 7 → u + d = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b g : Nat) :
    ((words.drop 28).take 8 = ["מה", "למטה", "בפר", "שבע", "אף", "למטה", "בשעיר", "שבע"]) ∧
    (b = 7 → g = b → g = 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SprinklingsOfTheGoat
