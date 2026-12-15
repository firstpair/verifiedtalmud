import VerifiedTalmud.Catalog
/-! 21a:2–3. First flag: atonement is written of it; second: it is treated like offerings. Offerings are by day, so is the heifer. Steps 1 reaping, 2 counting, 3 bringing: only bringing is by day. -/
namespace Talmud.HeiferByDayAndOmerByNight
open Catalog

def paragraph2 : List String := ["ולעריפת", "העגלה:", "אמרי", "דבי", "רבי", "ינאי", "כפרה", "כתיב", "בה", "כקדשים:", "ולטהרת", "מצורע:", "דכתיב", "(ויקרא", "יד,", "ב)", "זאת", "תהיה", "תורת", "המצורע", "ביום", "טהרתו:"]
def paragraph3 : List String := ["כל", "הלילה", "כשר", "לקצירת", "העומר", "וכו':", "דאמר", "מר", "קצירה", "וספירה", "בלילה", "והבאה", "ביום:", "ולהקטר", "חלבים", "ואברים:", "דכתיב", "(ויקרא", "ו,", "ב)", "כל", "הלילה", "עד", "הבוקר:"]

def words : List String := paragraph2 ++ paragraph3
abbrev byDay (atonement : Bool) (offeringLike : Bool) : Bool := atonement && offeringLike
abbrev omerStep (step : Nat) : Bool := decide (step = 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 4).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 6).take 4 = ["כפרה", "כתיב", "בה", "כקדשים:"]) ∧
    (byDay true true = true ∧ byDay a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 30).take 5 = ["קצירה", "וספירה", "בלילה", "והבאה", "ביום:"]) ∧
    (omerStep 3 = true ∧ omerStep 1 = false ∧ omerStep 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeiferByDayAndOmerByNight
