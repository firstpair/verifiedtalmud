import VerifiedTalmud.Catalog
/-! 65a:10–11. The flags mark the comparison to burning and pinching above the red line. Since burning is atop the altar, pinching must be there too. The flags mark the verbal analogy of “and pinch” and the bird burnt offering. Like the bird sin offering, it is pinched opposite the nape. -/
namespace Talmud.PinchingAtopTheAltarAtTheNape
open Catalog

def paragraph10 : List String := ["יכול", "ימלקנה", "בין", "מלמעלה", "בין", "מלמטה", "ת\"ל", "ומלק", "והקטיר", "מה", "הקטרה", "בראש", "המזבח", "אף", "מליקה", "בראש", "המזבח"]
def paragraph11 : List String := ["ומלק", "ממול", "עורף", "אתה", "אומר", "ממול", "עורף", "או", "אינו", "אלא", "מן", "הצואר", "ודין", "הוא", "נאמר", "כאן", "ומלק", "ונאמר", "להלן", "(ויקרא", "ה,", "ח)", "ומלק", "מה", "להלן", "ממול", "עורף", "אף", "כאן", "ממול", "עורף"]

def words : List String := paragraph10 ++ paragraph11
abbrev pinchPlace (likeBurning aboveLine : Bool) := !likeBurning || aboveLine
abbrev atNape (gezeraShava burntOffering : Bool) := gezeraShava && burntOffering

theorem textualCase  :
    ((words.drop 9).take 8 = ["מה", "הקטרה", "בראש", "המזבח", "אף", "מליקה", "בראש", "המזבח"]) ∧
    (pinchPlace true true = true ∧ pinchPlace true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 40).take 8 = ["מה", "להלן", "ממול", "עורף", "אף", "כאן", "ממול", "עורף"]) ∧
    (atNape true true = true ∧ atNape false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PinchingAtopTheAltarAtTheNape
