import VerifiedTalmud.Catalog
/-! 82b:2–3. Rabbi (Yehuda HaNasi) says the world needs both perfumers and tanners, yet fortunate is the perfumer and woe to the tanner. The flags say whether the trade is perfumery and whether it is tanning. Rabbi Meir (ר"מ) says to teach a clean and easy trade and to pray to the One whose wealth it is. The first flag says one has a trade, the second that one receives mercy from above; wealth depends on the second alone. -/
namespace Talmud.TradesOfPerfumersAndTanners
open Catalog

def paragraph2 : List String := ["תניא", "רבי", "אומר", "אין", "לך", "אומנות", "שעוברת", "מן", "העולם", "אשרי", "מי", "שרואה", "את", "הוריו", "באומנות", "מעולה", "אוי", "לו", "למי", "שרואה", "את", "הוריו", "באומנות", "פגומה", "אי", "אפשר", "לעולם", "בלא", "בסם", "ובלא", "בורסקי", "אשרי", "מי", "שאומנותו", "בסם", "ואוי", "לו", "מי", "שאומנותו", "בורסקי", "אי", "אפשר", "לעולם", "בלא", "זכרים", "ובלא", "נקבות", "אשרי", "מי", "שבניו", "זכרים", "ואוי", "לו", "למי", "שבניו", "נקיבות"]
def paragraph3 : List String := ["ר\"מ", "אומר", "לעולם", "ילמד", "אדם", "לבנו", "אומנות", "נקיה", "וקלה", "ויבקש", "רחמים", "למי", "שהעושר", "והנכסים", "שלו", "שאין", "עניות", "מן", "האומנות", "ואין", "עשירות", "מן", "האומנות", "אלא", "למי", "שהעושר", "שלו", "שנאמר", "(חגי", "ב,", "ח)", "לי", "הכסף", "ולי", "הזהב", "נאם", "ה'", "צבאות"]

def words : List String := paragraph2 ++ paragraph3
abbrev fortunate (perfumer tanner : Bool) : Bool := perfumer && !tanner
abbrev wealthy (trade mercy : Bool) : Bool := mercy

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["תניא", "רבי", "אומר"]) else
  if p = «rabbi-meir» then decide ((words.drop 56).take 3 = ["ר\"מ", "אומר", "לעולם"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 9 = ["אשרי", "מי", "שאומנותו", "בסם", "ואוי", "לו", "מי", "שאומנותו", "בורסקי"]) ∧
    (fortunate p true = false ∧ fortunate true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t m : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 71).take 8 = ["שאין", "עניות", "מן", "האומנות", "ואין", "עשירות", "מן", "האומנות"]) ∧
    (wealthy t m = m ∧ wealthy true false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

end Talmud.TradesOfPerfumersAndTanners
