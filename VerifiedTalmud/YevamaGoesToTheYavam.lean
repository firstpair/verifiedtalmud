import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31b:13–15. Rabbi Ami: even from Tiberias to Tzippori, though Tiberias has the greater court. The first flag marks the yavam’s city, the second a long or downward journey. Rav Kahana cites Deuteronomy 25:8. The elders are those of his city. The passage leaves Kahana’s generation open. -/
namespace Talmud.YevamaGoesToTheYavam
open Catalog

def paragraph13 : List String := ["והיבמה", "הולכת", "אחר", "היבם", "להתירה"]
def paragraph14 : List String := ["עד", "כמה", "אמר", "רבי", "אמי", "אפילו", "מטבריא", "לצפורי"]
def paragraph15 : List String := ["אמר", "רב", "כהנא", "מאי", "קרא", "(דברים", "כה,", "ח)", "וקראו", "לו", "זקני", "עירו", "ולא", "זקני", "עירה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev hearingAt (hisCity farAway : Bool) : Bool := hisCity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 8).take 2 = ["רבי", "אמי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 14).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 10).take 3 = ["אפילו", "מטבריא", "לצפורי"]) ∧
    (hearingAt true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f h : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 25).take 3 = ["ולא", "זקני", "עירה"]) ∧
    (hearingAt false f = false ∧ hearingAt h false = h) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

end Talmud.YevamaGoesToTheYavam
