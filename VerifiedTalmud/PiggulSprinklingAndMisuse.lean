import VerifiedTalmud.Catalog
/-! 5b:11–14. The first flag marks an offering of the most holy class, which is subject to misuse before sprinkling. Rav Giddel reports the rule in Rav’s name. The status stays what it was before the sprinkling. -/
namespace Talmud.PiggulSprinklingAndMisuse
open Catalog

def paragraph11 : List String := ["ת\"ש", "הפיגול", "לעולם", "מועלין", "בו"]
def paragraph12 : List String := ["לאו", "דלא", "זרק", "ושמע", "מינה", "היתר", "זריקה", "שנינו"]
def paragraph13 : List String := ["לא", "זרקה"]
def paragraph14 : List String := ["ומאי", "לעולם", "הא", "קא", "משמע", "לן", "כדרב", "גידל", "דאמר", "רב", "גידל", "אמר", "רב", "זריקת", "פיגול", "אינו", "מוציא", "מידי", "מעילה", "ואינו", "מביא", "לידי", "מעילה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev subject (mostHoly piggulSprinkled : Bool) := mostHoly

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 22).take 1 = ["גידל"]) else
  if p = «rav» then decide ((words.drop 26).take 3 = ["אמר", "רב", "זריקת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 4 = ["הפיגול", "לעולם", "מועלין", "בו"] ∧
     (words.drop 30).take 4 = ["אינו", "מוציא", "מידי", "מעילה"]) ∧
    (subject true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 34).take 4 = ["ואינו", "מביא", "לידי", "מעילה"]) ∧
    (subject false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PiggulSprinklingAndMisuse
