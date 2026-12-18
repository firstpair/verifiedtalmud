import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ShushanRods
open Catalog
set_option autoImplicit false

def medium (p : Person) (cubits hands : Nat) := p = «rabbi-yochanan-b-napacha» ∧ hands = 6*cubits
def table (p : Person) (n length width : Nat) := p = «rabbi-meir» ∧ length=12*n ∧ width=6*n

def attribution5 : List String := ["וכמה", "אמה", "בינונית", "אמר", "ר'", "יוחנן", "ששה", "טפחים", "אמר", "רבי", "יוסי", "בר", "אבין", "אף", "אנן", "נמי", "תנינא", "רבי", "מאיר", "אומר", "השלחן", "ארכו", "שנים", "עשר", "ורחבו", "ששה"]
def attribution6 : List String := ["מכלל", "דהויא", "אמה", "דנפישא", "מינה", "אין", "והא", "תנן", "שתי", "אמות", "היו", "בשושן", "הבירה", "אחת", "על", "קרן", "מזרחית", "צפונית", "ואחת", "על", "קרן", "מזרחית", "דרומית", "שעל", "קרן", "מזרחית", "צפונית", "יתירה", "על", "של", "משה", "חצי", "אצבע", "שעל", "קרן", "מזרחית", "דרומית", "היתה", "יתירה", "עליה", "חצי", "אצבע", "נמצאת", "יתירה", "על", "של", "משה", "אצבע"]

def participant (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution5.drop 9).take 4 = ["רבי", "יוסי", "בר", "אבין"]) else
  if p = «moses» then decide ((attribution6.drop 29).take 3 = ["של", "משה", "חצי"]) else
  false

theorem recover (n a b : Nat) (t : table «rabbi-meir» n a b) :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «moses» = true) ∧
    (medium «rabbi-yochanan-b-napacha» (2*n) a ∧ medium «rabbi-yochanan-b-napacha» n b ∧ a=2*b) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-meir» := by decide
  unfold medium table at *
  grind

theorem unique (h : Nat) (dims : table «rabbi-meir» 1 (2*h) h) (n : Nat) :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «moses» = true) ∧
    (medium «rabbi-yochanan-b-napacha» n (n*h)) := by
  refine ⟨by decide, ?_⟩
  have x : h=6 := by unfold table at dims; omega
  subst h
  exact ⟨rfl,Nat.mul_comm _ _⟩

end Talmud.ShushanRods
