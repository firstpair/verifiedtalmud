import VerifiedTalmud.Catalog
/-! 72b:3–4. Whether one expounds the “and” of “and on the day”: one who does limits the act to daytime even in its time. The flags mark in its time and that exposition. Notar burned in its time is burned only by day; not in its time it is burned by day or by night. -/
namespace Talmud.YochananOnBurningNotarByDay
open Catalog

def paragraph3 : List String := ["אלא", "דכולי", "עלמא", "משוך", "דרבנן", "וקטן", "שעבר", "זמנו", "דאורייתא", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "דרשינן", "וביום", "ומר", "סבר", "לא", "דרשינן", "וביום"]
def paragraph4 : List String := ["כי", "הא", "דיתיב", "רבי", "יוחנן", "וקדריש", "נותר", "בזמנו", "אינו", "נשרף", "אלא", "ביום", "שלא", "בזמנו", "נשרף", "בין", "ביום", "בין", "בלילה"]

def words : List String := paragraph3 ++ paragraph4
abbrev byDayOnly (inTime expoundVav : Bool) : Bool := inTime && expoundVav

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 9 = ["מר", "סבר", "דרשינן", "וביום", "ומר", "סבר", "לא", "דרשינן", "וביום"]) ∧
    (byDayOnly true true = true ∧ byDayOnly true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 7 = ["שלא", "בזמנו", "נשרף", "בין", "ביום", "בין", "בלילה"]) ∧
    (byDayOnly false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.YochananOnBurningNotarByDay
