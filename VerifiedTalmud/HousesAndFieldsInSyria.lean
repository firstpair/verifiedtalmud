import VerifiedTalmud.Catalog
/-! 21a:9–10. Place 0 is Eretz Yisrael, 1 is Syria and 2 is abroad; the flags mark a sale rather than a rental and a field rather than a house. Only selling a field is forbidden, since a field has two concerns and a house has one. -/
namespace Talmud.HousesAndFieldsInSyria
open Catalog

def paragraph9 : List String := ["רבי", "יוסי", "אומר", "בארץ", "ישראל", "משכירין", "להם", "בתים", "וכו':", "מ\"ט", "שדות", "דאית", "בהו", "תרתי", "גזרו", "בהו", "רבנן", "בתים", "דלית", "בהו", "תרתי", "לא", "גזרו", "בהו", "רבנן:"]
def paragraph10 : List String := ["ובסוריא", "מוכרין", "וכו':", "מ\"ט", "קסבר", "כיבוש", "יחיד", "לא", "שמיה", "כיבוש", "ושדה", "דאית", "בה", "תרתי", "גזרו", "בה", "רבנן", "בתים", "דלית", "בהו", "תרתי", "לא", "גזרו", "בהו", "רבנן:"]

def words : List String := paragraph9 ++ paragraph10
abbrev permitted (place : Nat) (sale field : Bool) : Bool := if place = 0 then !sale && !field else if place = 1 then !(sale && field) else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 1 = ["יוסי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 7 = ["שדות", "דאית", "בהו", "תרתי", "גזרו", "בהו", "רבנן"]) ∧
    (permitted 0 false f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 29).take 6 = ["קסבר", "כיבוש", "יחיד", "לא", "שמיה", "כיבוש"]) ∧
    (permitted 1 s f = false ↔ (s = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.HousesAndFieldsInSyria
