import VerifiedTalmud.Catalog
/-! 9b:18–19. Model the condition reported by Rava from Bar Ahina. Other stands for satisfaction of all independent requirements, permitted for the possibility of permitted intercourse. Keep independent requirements fixed between two proposed betrothals. -/
namespace Talmud.RavaBetrothalFilter
open Catalog

def paragraph18 : List String := ["ולרבא", "דאמר", "בר", "אהינא", "אסברה", "לי", "(דברים", "כד,", "א)", "כי", "יקח", "איש", "אשה", "ובעלה", "קידושין", "המסורין", "לביאה", "הוו", "קידושין", "קידושין", "שאין", "מסורין", "לביאה", "לא", "הוו", "קידושין", "מאי", "איכא", "למימר"]
def paragraph19 : List String := ["אם", "כן", "נכתוב", "קרא", "או", "בעלה", "מאי", "ובעלה", "שמע", "מינה", "כולהו"]

def words : List String := paragraph18 ++ paragraph19
abbrev effective (p : Person) (other permitted : Bool) := decide (p = «rava») && other && permitted

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ולרבא"]) else
  false

theorem textualCase (other permitted : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 5 = ["קידושין", "המסורין", "לביאה", "הוו", "קידושין"] ∧
     (words.drop 19).take 7 = ["קידושין", "שאין", "מסורין", "לביאה", "לא", "הוו", "קידושין"]) ∧
    (effective «rava» other permitted ≠ other ↔ other = true ∧ permitted = false) := by
  refine ⟨by decide, ?_⟩
  cases other <;> cases permitted <;> decide

theorem consequence (ok x y : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["ולרבא", "דאמר", "בר", "אהינא", "אסברה", "לי"]) ∧
    (effective «rava» ok x ≠ effective «rava» ok y ↔ ok = true ∧ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases ok <;> cases x <;> cases y <;> decide

end Talmud.RavaBetrothalFilter
