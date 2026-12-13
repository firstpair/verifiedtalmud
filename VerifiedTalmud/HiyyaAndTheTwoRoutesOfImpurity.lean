import VerifiedTalmud.Catalog
/-! 21b:9–10. Isolate the objection to explaining burial by impurity through either contact or carrying. With burial required, eliminating one route is decisive only if the other is already excluded. No rule that requires at least one of these two routes whenever burial is required can also accept this reported case. The statement does not rule out other reasons for burial. -/
namespace Talmud.HiyyaAndTheTwoRoutesOfImpurity
open Catalog

def paragraph9 : List String := ["מתני׳", "רבי", "אליעזר", "בן", "יעקב", "אומר", "בהמה", "גסה", "ששפעה", "חררת", "דם", "הרי", "זו", "תקבר", "ופטורה", "מן", "הבכורה:"]
def paragraph10 : List String := ["גמ׳", "תני", "רבי", "חייא", "אינה", "מטמאה", "לא", "במגע", "ולא", "במשא", "ומאחר", "דאינה", "מטמאה", "לא", "במגע", "ולא", "במשא", "אמאי", "תקבר"]

def words : List String := paragraph9 ++ paragraph10
def route (contact carrying : Bool) := contact || carrying
def conflict (buried contact carrying : Bool) := buried && !route contact carrying

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 19).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 11).take 3 = ["הרי", "זו", "תקבר"] ∧
     (words.drop 21).take 6 = ["אינה", "מטמאה", "לא", "במגע", "ולא", "במשא"] ∧
     (words.drop 34).take 2 = ["אמאי", "תקבר"]) ∧
    (conflict true false c ≠ conflict true true c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 13).take 4 = ["תקבר", "ופטורה", "מן", "הבכורה:"] ∧
     (words.drop 27).take 7 = ["ומאחר", "דאינה", "מטמאה", "לא", "במגע", "ולא", "במשא"]) ∧
    (¬ ∃ explain : Bool → Bool → Bool, explain false false = true ∧ ∀ x y, explain x y = true → route x y = true) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨e,h,k⟩; have t := k false false h; contradiction

end Talmud.HiyyaAndTheTwoRoutesOfImpurity
