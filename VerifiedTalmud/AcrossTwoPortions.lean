import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AcrossTwoPortions
open Catalog

/- SOURCE: Sotah 13b:20–23.
MODELING: Model Rabbi Yehuda's four mil between Moses' death and burial locations as a direct span divided at any intermediate point. The units per mil are arbitrary and positive. This is a distance argument within the exposition, not a reconstruction of geography or agency. -/

def spanRecord (p : Person) (unit : Nat) (firstLeg : Nat) (lastLeg : Nat) := p=«rabbi-yehudah-b-ilai» ∧ unit>0 ∧ firstLeg+lastLeg=4*unit

def attribution20 : List String := ["(ותניא)", "א\"ר", "יהודה", "אילמלא", "מקרא", "כתוב", "אי", "אפשר", "לאומרו", "היכן", "משה", "מת", "בחלקו", "של", "ראובן", "דכתיב", "(דברים", "לד,", "א)", "ויעל", "משה", "מערבות", "מואב", "אל", "הר", "נבו", "ונבו", "בחלקו", "של", "ראובן", "קיימא", "דכתיב", "(במדבר", "לב,", "לז)", "ובני", "ראובן", "בנו", "וגו'", "ואת", "נבו", "וגו'"]
def attribution21 : List String := ["(נבו", "ששם", "מתו", "ג'", "נביאים", "משה", "ואהרן", "ומרים)"]
def attribution22 : List String := ["והיכן", "משה", "קבור", "בחלקו", "של", "גד", "דכתיב", "(דברים", "לג,", "כא)", "וירא", "ראשית", "לו", "וגו'", "ומחלקו", "של", "ראובן", "עד", "חלקו", "של", "גד", "כמה", "הוי", "ארבעה", "מילין", "אותן", "ארבעה", "מילין", "מי", "הוליכו"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution20.drop 9).take 2 = ["היכן", "משה"]) else
  if p = «reuben» then decide ((attribution20.drop 13).take 3 = ["של", "ראובן", "דכתיב"]) else
  if p = «aaron» then decide ((attribution21.drop 6).take 1 = ["ואהרן"]) else
  if p = «miriam» then decide ((attribution21.drop 7).take 1 = ["ומרים)"]) else
  if p = «gad» then decide ((attribution22.drop 4).take 3 = ["של", "גד", "דכתיב"]) else
  false

theorem longerSegment (unit : Nat) (firstLeg : Nat) (lastLeg : Nat) : (participant «moses» = true ∧
     participant «reuben» = true ∧
     participant «aaron» = true ∧
     participant «miriam» = true ∧
     participant «gad» = true) ∧
    (spanRecord «rabbi-yehudah-b-ilai» unit firstLeg lastLeg → (2*unit≤firstLeg ∨ 2*unit≤lastLeg) ∧ (firstLeg≠lastLeg → 2*unit<firstLeg ∨ 2*unit<lastLeg)) := by
  refine ⟨by decide, ?_⟩
  unfold spanRecord at *
  grind

theorem forcedDisplacement (unit : Nat) (firstLeg : Nat) (lastLeg : Nat) : (participant «moses» = true ∧
     participant «reuben» = true ∧
     participant «aaron» = true ∧
     participant «miriam» = true ∧
     participant «gad» = true) ∧
    (spanRecord «rabbi-yehudah-b-ilai» unit firstLeg lastLeg → firstLeg<unit → 3*unit<lastLeg ∧ firstLeg<lastLeg) := by
  refine ⟨by decide, ?_⟩
  unfold spanRecord at *
  grind

end Talmud.AcrossTwoPortions
