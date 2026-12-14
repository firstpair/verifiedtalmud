import VerifiedTalmud.Catalog
/-! 28b:5–7. Rabbi Yoḥanan holds that money acquires by Torah law and that pulling was decreed. The flag marks a common case, where the decree applies. A true flag selects Rav Sheshet’s view. The opposing view is cited by abbreviation and is not named. -/
namespace Talmud.MoneyAcquiresByTorahLaw
open Catalog

def paragraph5 : List String := ["מ\"ט", "סבר", "לה", "כר'", "יוחנן", "דאמר", "דבר", "תורה", "מעות", "קונות", "ומה", "טעם", "אמרו", "משיכה", "קונה", "גזירה", "שמא", "יאמר", "לו", "נשרפו", "חיטיך", "בעלייה"]
def paragraph6 : List String := ["מילתא", "דשכיח", "גזרו", "בה", "רבנן", "מילתא", "דלא", "שכיח", "לא", "גזרו", "בה", "רבנן"]
def paragraph7 : List String := ["ולר\"ל", "דאמר", "משיכה", "מפורשת", "מן", "התורה", "הניחא", "אי", "סבר", "לה", "כרב", "ששת", "דאמר", "פירות", "עבדי", "חליפין", "מתרץ", "כרב", "ששת"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev decreed (common : Bool) := common
abbrev produceExchanges (sheshet : Bool) := sheshet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["יוחנן", "דאמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 44).take 2 = ["כרב", "ששת"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 4 = ["דבר", "תורה", "מעות", "קונות"] ∧
     (words.drop 22).take 12 = ["מילתא", "דשכיח", "גזרו", "בה", "רבנן", "מילתא", "דלא", "שכיח", "לא", "גזרו", "בה", "רבנן"]) ∧
    (decreed c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 44).take 6 = ["כרב", "ששת", "דאמר", "פירות", "עבדי", "חליפין"]) ∧
    (produceExchanges s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MoneyAcquiresByTorahLaw
