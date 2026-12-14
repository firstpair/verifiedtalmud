import VerifiedTalmud.Catalog
/-! 10b:7–8. The first flag selects the view Rabbi Yoḥanan reports from Rabbi Yannai, the second a minor girl. Reish Lakish, in the name of Abba Kohen Bardela, denies her a courtyard and four cubits; Rabbi Yannai grants both. The first flag derives the courtyard from the hand, otherwise from agency; a minor girl has a hand but no agency. So her courtyard counts exactly when it is derived from the hand. -/
namespace Talmud.MinorGirlCourtyardAcquisition
open Catalog

def paragraph7 : List String := ["ואמר", "ריש", "לקיש", "משום", "אבא", "כהן", "ברדלא", "קטנה", "אין", "לה", "חצר", "ואין", "לה", "ארבע", "אמות", "ור'", "יוחנן", "משום", "ר'", "ינאי", "אמר", "יש", "לה", "חצר", "ויש", "לה", "ארבע", "אמות"]
def paragraph8 : List String := ["במאי", "קמיפלגי", "מר", "סבר", "חצר", "משום", "ידה", "איתרבאי", "כי", "היכי", "דאית", "לה", "יד", "חצר", "נמי", "אית", "לה", "ומר", "סבר", "חצר", "משום", "שליחות", "איתרבאי", "וכי", "היכי", "דשליחות", "לית", "לה", "חצר", "נמי", "לית", "לה"]

def words : List String := paragraph7 ++ paragraph8
abbrev acquiresByCourtyard (yannaiView minorGirl : Bool) := yannaiView || !minorGirl
abbrev hasCourtyard (viaHand hasHand hasAgency : Bool) := if viaHand then hasHand else hasAgency

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «abba-cohen-b-delaiah» then decide ((words.drop 4).take 3 = ["אבא", "כהן", "ברדלא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 19).take 1 = ["ינאי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abba-cohen-b-delaiah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 7).take 8 = ["קטנה", "אין", "לה", "חצר", "ואין", "לה", "ארבע", "אמות"]) ∧
    (acquiresByCourtyard false true = false ∧ acquiresByCourtyard true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abba-cohen-b-delaiah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 36).take 9 = ["כי", "היכי", "דאית", "לה", "יד", "חצר", "נמי", "אית", "לה"]) ∧
    (hasCourtyard v true false = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.MinorGirlCourtyardAcquisition
