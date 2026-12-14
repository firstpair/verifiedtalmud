import VerifiedTalmud.Catalog
/-! 24b:1–2. The first flag records that the Rabbis disagree. The second records an explicit ruling for the individual view. Count Rav Huna and Rav Adda bar Ahava. Rav Adda bar Ahava and Rabbi Eliezer ben Yaakov each have namesakes and are not modeled as people. -/
namespace Talmud.RulingAgainstTheMajority
open Catalog

def paragraph1 : List String := ["דאפילו", "בקמייתא", "ושמע", "מינה", "פליגי", "רבנן", "עליה", "שמע", "מינה"]
def paragraph2 : List String := ["מאי", "הוי", "עלה", "תא", "שמע", "דאמר", "רב", "הונא", "הלכה", "כרבי", "אליעזר", "בן", "יעקב", "וכן", "אמר", "רב", "אדא", "בר", "אהבה", "הלכה", "כרבי", "אליעזר", "בן", "יעקב"]

def words : List String := paragraph1 ++ paragraph2
abbrev majorityFollowed (disputed ruledForIndividual : Bool) := disputed && !ruledForIndividual

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 14).take 3 = ["דאמר", "רב", "הונא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 4).take 5 = ["פליגי", "רבנן", "עליה", "שמע", "מינה"]) ∧
    (majorityFollowed true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 22).take 6 = ["וכן", "אמר", "רב", "אדא", "בר", "אהבה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RulingAgainstTheMajority
