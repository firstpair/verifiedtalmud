import VerifiedTalmud.Catalog
/-! 102b:20–21. The verse gives the share to the priest who sprinkles its blood. The first flag marks one who may sprinkle, the second one otherwise fit to eat. A priest who immersed that day cannot perform the service, so he is excluded from the share; the abbrev contrasts him with a priest who may sprinkle. -/
namespace Talmud.SprinkleAndEatTheShare
open Catalog

def paragraph20 : List String := ["הרי", "הוא", "אומר", "(ויקרא", "ז,", "יד)", "לכהן", "הזורק", "את", "דם", "השלמים", "לו", "יהיה", "בא", "זרוק", "ואכול"]
def paragraph21 : List String := ["יצא", "טבול", "יום", "קוליו", "וחמוריו", "על", "ראשו", "אונן", "מימינו", "מחוסר", "כפרה", "משמאלו"]

def words : List String := paragraph20 ++ paragraph21
abbrev eatsShare (canSprinkle fit : Bool) : Bool := canSprinkle && fit

theorem textualCase (f : Bool) :
    ((words.drop 13).take 3 = ["בא", "זרוק", "ואכול"]) ∧
    (eatsShare false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 16).take 3 = ["יצא", "טבול", "יום"]) ∧
    (eatsShare false true = false ∧ eatsShare true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprinkleAndEatTheShare
