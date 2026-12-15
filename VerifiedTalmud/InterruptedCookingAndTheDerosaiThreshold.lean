import VerifiedTalmud.Catalog
/-! 38a:12–14. Assume prior Jewish cooking followed by removal to a basket and subsequent placement in the oven by another. Contrast turning food already cooking with starting it again after interruption. -/
namespace Talmud.InterruptedCookingAndTheDerosaiThreshold
open Catalog

def paragraph12 : List String := ["והאמר", "ר'", "אסי", "א\"ר", "יוחנן", "כל", "שהוא", "כמאכל", "בן", "דרוסאי", "אין", "בו", "משום", "בישולי", "עובדי", "כוכבים", "הא", "אינו", "כמאכל", "בן", "דרוסאי", "יש", "בו", "משום", "בשולי", "עובדי", "כוכבים"]
def paragraph13 : List String := ["התם", "כגון", "דאותביה", "בסילתא", "ושקליה", "עובד", "כוכבים", "ואותביה", "בתנורא"]
def paragraph14 : List String := ["תניא", "נמי", "הכי", "מניח", "ישראל", "בשר", "על", "גבי", "גחלים", "ובא", "עובד", "כוכבים", "ומהפך", "בו", "עד", "שיבא", "ישראל", "מבית", "הכנסת", "או", "מבית", "המדרש", "ואינו", "חושש", "שופתת", "אשה", "קדירה", "על", "גבי", "כירה", "ובאת", "עובדת", "כוכבים"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev exemptCooking (threshold uninterrupted : Bool) := threshold || uninterrupted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 2).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  if p = «ben-derosai» then decide ((words.drop 8).take 2 = ["בן", "דרוסאי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ben-derosai» = true ∧
     (words.drop 5).take 11 = ["כל", "שהוא", "כמאכל", "בן", "דרוסאי", "אין", "בו", "משום", "בישולי", "עובדי", "כוכבים"] ∧
     (words.drop 27).take 4 = ["התם", "כגון", "דאותביה", "בסילתא"]) ∧
    (exemptCooking t false = t ∧ exemptCooking true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ben-derosai» = true ∧
     (words.drop 39).take 6 = ["מניח", "ישראל", "בשר", "על", "גבי", "גחלים"] ∧
     (words.drop 48).take 12 = ["ומהפך", "בו", "עד", "שיבא", "ישראל", "מבית", "הכנסת", "או", "מבית", "המדרש", "ואינו", "חושש"]) ∧
    (exemptCooking t true ≠ exemptCooking t false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.InterruptedCookingAndTheDerosaiThreshold
