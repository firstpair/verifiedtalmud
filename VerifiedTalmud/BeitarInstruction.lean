import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BeitarInstruction
open Catalog

/- SOURCE: Gittin 58a:7.
MODELING: Shmuel transmits nested counts of four hundred. Count pupil places rather than unique inhabitants. -/

def inventory (p : Person) (buildings : Nat) (teachers : Nat) (pupils : Nat) := p=«shmuel-(amora)» ∧ buildings=400 ∧ teachers=400*buildings ∧ pupils=400*teachers

def attribution7 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבן", "שמעון", "בן", "גמליאל", "מאי", "דכתיב", "(איכה", "ג,", "נא)", "עיני", "עוללה", "לנפשי", "מכל", "בנות", "עירי", "ארבע", "מאות", "בתי", "כנסיות", "היו", "בכרך", "ביתר", "ובכל", "אחת", "ואחת", "היו", "בה", "ארבע", "מאות", "מלמדי", "תינוקות", "וכל", "אחד", "ואחד", "היו", "לפניו", "ארבע", "מאות", "תינוקות", "של", "בית", "רבן"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution7.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution7.drop 6).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem nestedTotal (buildings : Nat) (teachers : Nat) (pupils : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (inventory «shmuel-(amora)» buildings teachers pupils → teachers=160000 ∧ pupils=64000000) := by
  refine ⟨by decide, ?_⟩
  unfold inventory at *
  grind

theorem perBuilding (buildings : Nat) (teachers : Nat) (pupils : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (inventory «shmuel-(amora)» buildings teachers pupils → pupils-160000=160000*(buildings-1)) := by
  refine ⟨by decide, ?_⟩
  unfold inventory at *
  grind

end Talmud.BeitarInstruction
