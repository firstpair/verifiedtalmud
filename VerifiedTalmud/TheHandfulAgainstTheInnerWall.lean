import VerifiedTalmud.Catalog
/-! 47b:13. Rav Pappa’s handful is inside but lacks the conventional resting position. Only this intermediate location splits the two criteria. Use the bottom for conventional placement. Both readings accept it, both reject the exterior, and neither ruling on the wall is forced by the agreed cases. -/
namespace Talmud.TheHandfulAgainstTheInnerWall
open Catalog

def words : List String := ["בעי"]

def context48ap1 : List String := ["רב", "פפא", "דבקיה", "לקומץ", "בדופניה", "דמנא", "מאי", "תוך", "כלי", "בעינן", "והא", "איכא", "או", "דילמא", "הנחה", "בתוכו", "כתקנו", "בעינן", "והא", "ליכא", "תיקו"]
inductive Place where
  | outside | wall | bottom
  deriving DecidableEq
def passes (strict : Bool) (p : Place) := p != .outside && (!strict || p == .bottom)
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context48ap1.drop 0).take 6 = ["רב", "פפא", "דבקיה", "לקומץ", "בדופניה", "דמנא"]) else
  false

theorem textualCase (p : Place) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 1 = ["בעי"]) ∧
    (((context48ap1.drop 7).take 5 = ["תוך", "כלי", "בעינן", "והא", "איכא"] ∧ (context48ap1.drop 12).take 9 = ["או", "דילמא", "הנחה", "בתוכו", "כתקנו", "בעינן", "והא", "ליכא", "תיקו"]) ∧ (passes false p ≠ passes true p ↔ p = .wall)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (strict : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 1 = ["בעי"]) ∧
    (((context48ap1.drop 7).take 5 = ["תוך", "כלי", "בעינן", "והא", "איכא"] ∧ (context48ap1.drop 12).take 9 = ["או", "דילמא", "הנחה", "בתוכו", "כתקנו", "בעינן", "והא", "ליכא", "תיקו"]) ∧ (passes strict .bottom = true ∧ passes strict .outside = false ∧ (passes strict .wall = true ↔ strict = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases strict <;> decide

end Talmud.TheHandfulAgainstTheInnerWall
