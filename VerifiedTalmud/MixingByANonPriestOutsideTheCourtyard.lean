import VerifiedTalmud.Catalog
/-! 9a:5–6. The first flag marks mixing done outside the courtyard wall, the second that we follow Rabbi Yoḥanan. Reish Lakish argues that since mixing needs no priest, it needs no inner location either, so on his view it is valid wherever done. The flags are as before. Rabbi Yoḥanan disqualifies it because the meal offering is prepared in a service vessel; the baraita rules mixing by a non-priest valid but outside the courtyard wall disqualified. -/
namespace Talmud.MixingByANonPriestOutsideTheCourtyard
open Catalog

def paragraph5 : List String := ["מקמיצה", "ואילך", "מצות", "כהונה", "לימד", "על", "יציקה", "ובלילה", "שכשרין", "בזר", "ומדכהונה", "לא", "בעיא", "פנים", "נמי", "לא", "בעיא"]
def paragraph6 : List String := ["ורבי", "יוחנן", "אמר", "פסולה", "כיון", "דעשייתה", "בכלי", "הוא", "נהי", "דכהונה", "לא", "בעיא", "פנים", "מיהת", "בעיא", "תניא", "כוותיה", "דר'", "יוחנן", "בללה", "זר", "כשרה", "חוץ", "לחומת", "העזרה", "פסולה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev mixingValid (outside yochanansView : Bool) : Bool := !(outside && yochanansView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["ומדכהונה", "לא", "בעיא", "פנים", "נמי", "לא", "בעיא"]) ∧
    (mixingValid o false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 6 = ["בללה", "זר", "כשרה", "חוץ", "לחומת", "העזרה"]) ∧
    (mixingValid true y = !y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.MixingByANonPriestOutsideTheCourtyard
