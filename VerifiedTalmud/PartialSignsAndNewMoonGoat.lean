import VerifiedTalmud.Catalog
/-! 17a:12–13. The flags record that its head and that most of its body resemble the mother. Take partial signs as lacking at least the majority of the body. -/
namespace Talmud.PartialSignsAndNewMoonGoat
open Catalog

def paragraph12 : List String := ["רב", "אשי", "אמר", "כגון", "שיש", "בו", "מקצת", "סימנין", "ומאן", "חכמים", "ר\"ש", "דאמר", "עד", "שיהא", "ראשו", "ורובו", "דומה", "לאמו:"]
def paragraph13 : List String := ["אמר", "רבי", "יוחנן", "מודה", "ר\"מ", "בשעיר", "של", "ראש", "חדש", "דבעינן", "בן", "שעירה", "מאי", "טעמא", "אמר", "קרא", "(במדבר", "כח", "טו)", "אחד", "המיוחד", "ובא", "מששת", "ימי", "בראשית"]

def words : List String := paragraph12 ++ paragraph13
abbrev shimonOk (head most : Bool) := head && most

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (h m : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 6 = ["עד", "שיהא", "ראשו", "ורובו", "דומה", "לאמו:"]) ∧
    (shimonOk h m = true ↔ h = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 5 = ["כגון", "שיש", "בו", "מקצת", "סימנין"]) ∧
    (shimonOk h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PartialSignsAndNewMoonGoat
