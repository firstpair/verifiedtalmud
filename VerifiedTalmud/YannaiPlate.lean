import VerifiedTalmud.Catalog
/-! 66a:9. Align the instruction with the narrated response. The model concerns the wording, not the motive alleged. -/
namespace Talmud.YannaiPlate
open Catalog

def request : List String := ["הקם", "להם", "בציץ", "שבין", "עיניך"]
def action : List String := ["הקים", "להם", "בציץ", "שבין", "עיניו"]

def frame (p : Person) (l : List String) :=
  (p = «eleazar-b-pahora» ∧ l = request) ∨ (p = «yannai» ∧ l = action)

theorem core (p : Person) (l : List String) (h : frame p l) :
    (l.drop 1).take 3 = ["להם","בציץ","שבין"] := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

theorem personShift (p : Person) (l : List String) (h : frame p l) :
    (l[4]? = some "עיניך" ↔ p = «eleazar-b-pahora») ∧ (l[4]? = some "עיניו" ↔ p = «yannai») := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

end Talmud.YannaiPlate
