import VerifiedTalmud.Catalog
import VerifiedTalmud.PropheticHeading
/-! Berakhot 35b:2–3 and Pesachim 87b:9. Read the patronymic after the prefixed name in the first passage and the unprefixed name in the second. -/
namespace Talmud.TwoJeroboams
open Catalog

def reproach : List String := ["לירבעם", "בן", "נבט"]

def evidence (p : Person) (ws : List String) :=
  (p = «yerovam-(son-of-nebat)» ∧ ws = reproach) ∨ (p = «yerovam-(son-of-jehoash)» ∧ ws = (PropheticHeading.headingWords.drop 7).take 3)
theorem disambiguate (p : Person) (ws : List String) (h : evidence p ws) :
    (ws.drop 1 = ["בן","נבט"] ↔ p = «yerovam-(son-of-nebat)») ∧
    (ws.drop 1 = ["בן","יואש"] ↔ p = «yerovam-(son-of-jehoash)») := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
def comparison (speaker subject father : Person) :=
  speaker = «rabbi-hanina-b-pappa» ∧ subject = «yerovam-(son-of-nebat)» ∧ father = «nevat»
theorem distinct (k : Person) :
    comparison «rabbi-hanina-b-pappa» k «nevat» → ¬ PropheticHeading.heading «hoshea-(the-prophet)» k := by
  rintro ⟨_,rfl,_⟩
  unfold PropheticHeading.heading
  decide

end Talmud.TwoJeroboams
