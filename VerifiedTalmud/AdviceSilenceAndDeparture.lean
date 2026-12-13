import VerifiedTalmud.Catalog
/-! 11a:13. The narrative separates counsel, silence, and flight. Within the named trio, each response identifies a unique participant. Among those who did not advise, excluding Job’s silence leaves Jethro, whose descendants are singled out for the seat in the Chamber of Hewn Stone. -/
namespace Talmud.AdviceSilenceAndDeparture
open Catalog

def words : List String := ["בלעם", "שיעץ", "נהרג", "איוב", "ששתק", "נידון", "ביסורין", "יתרו", "שברח", "זכו", "מבני", "בניו", "שישבו", "בלשכת", "הגזית", "שנאמר", "(דברי", "הימים", "א", "ב,", "נה)", "ומשפחות", "סופרים", "יושבי", "יעבץ", "תרעתים", "שמעתים", "סוכתים", "המה", "הקנים", "הבאים", "מחמת", "אבי", "בית", "רכב", "וכתיב", "(שופטים", "א,", "טז)", "ובני", "קיני", "חתן", "משה", "וגו'"]

def response (p : Person) := if p = «balaam» then 0 else if p = «job-of-uz» then 1 else 2
def three (p : Person) := p = «balaam» ∨ p = «job-of-uz» ∨ p = «yitro»

def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((words.drop 0).take 1 = ["בלעם"]) else
  if p = «job-of-uz» then decide ((words.drop 3).take 1 = ["איוב"]) else
  if p = «yitro» then decide ((words.drop 7).take 1 = ["יתרו"]) else
  false

theorem textualCase (a b : Person) :
    (inPassage «balaam» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 0).take 9 = ["בלעם", "שיעץ", "נהרג", "איוב", "ששתק", "נידון", "ביסורין", "יתרו", "שברח"]) ∧
    (three a → three b → response a = response b → a = b) := by
  refine ⟨by decide, ?_⟩
  unfold three
  rintro (rfl|rfl|rfl) (rfl|rfl|rfl) <;> decide

theorem consequence (p : Person) :
    (inPassage «balaam» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 3).take 4 = ["איוב", "ששתק", "נידון", "ביסורין"] ∧
     (words.drop 7).take 8 = ["יתרו", "שברח", "זכו", "מבני", "בניו", "שישבו", "בלשכת", "הגזית"]) ∧
    (three p → response p ≠ 0 → (response p ≠ 1 ↔ p = «yitro»)) := by
  refine ⟨by decide, ?_⟩
  unfold three
  rintro (rfl|rfl|rfl) <;> decide

end Talmud.AdviceSilenceAndDeparture
