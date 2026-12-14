import VerifiedTalmud.Catalog
/-! 46b:8–9. The third flag selects the measure of crumbling under a fingernail in place of the measure of not bleeding when pierced. The first measure asks whether a puncture yields a drop of blood. Rabbi Yose ben HaMeshullam asks whether it crumbles under a fingernail. -/
namespace Talmud.DriedLungMeasure
open Catalog

def paragraph8 : List String := ["ואמר", "רבא", "ריאה", "שיבשה", "מקצתה", "טרפה", "וכמה", "אמר", "רב", "פפי", "משמיה", "דרבא", "כדי", "שתפרך", "בצפורן"]
def paragraph9 : List String := ["כמאן", "כרבי", "יוסי", "בן", "המשולם", "דתניא", "איזו", "היא", "יבשה", "שאם", "תינקב", "ואינה", "מוציאה", "טיפת", "דם", "רבי", "יוסי", "בן", "המשולם", "אומר", "יבשה", "כדי", "שתהא", "נפרכת", "בצפורן"]

def words : List String := paragraph8 ++ paragraph9
abbrev countsAsDry (bleeds crumbles strict : Bool) := if strict then crumbles else !bleeds

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  if p = «rav-pappi» then decide ((words.drop 8).take 2 = ["רב", "פפי"]) else
  if p = «rabbi-yose-b-hameshullam» then decide ((words.drop 30).take 4 = ["רבי", "יוסי", "בן", "המשולם"]) else
  false

theorem textualCase (b c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 12).take 3 = ["כדי", "שתפרך", "בצפורן"]) ∧
    (countsAsDry b c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence (b c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 24).take 6 = ["שאם", "תינקב", "ואינה", "מוציאה", "טיפת", "דם"]) ∧
    (countsAsDry b c false = !b ∧ countsAsDry b c true = c) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.DriedLungMeasure
