import VerifiedTalmud.Catalog
/-! 90a:9–11. The flags mark a liquid measure and its outer surface. Liquid measures were anointed inside and out; dry measures only inside, so their overflow is not sacred. Rabbi Akiva has liquid measures anointed on both sides and dry ones not at all. The flags mark a liquid and an overflow that came out of the vessel’s inside. Both measures were anointed only inside, but liquid overflow was displaced from within, while dry overflow was not. -/
namespace Talmud.AnointedMeasuresInsideAndOut
open Catalog

def paragraph9 : List String := ["תנא", "קמא", "סבר", "מדת", "הלח", "נמשחה", "בין", "מבפנים", "בין", "מבחוץ", "מדת", "יבש", "נמשחה", "מבפנים", "ולא", "נמשחה", "מבחוץ"]
def paragraph10 : List String := ["ורבי", "עקיבא", "סבר", "מדת", "הלח", "נמשחה", "בין", "מבפנים", "בין", "מבחוץ", "מדת", "יבש", "לא", "נמשחה", "כל", "עיקר"]
def paragraph11 : List String := ["ורבי", "יוסי", "סבר", "אידי", "ואידי", "נמשחה", "מבפנים", "ולא", "נמשחה", "מבחוץ", "והכא", "היינו", "טעמא", "דלח", "נעקר", "ומגווה", "דמנא", "קא", "אתי", "והיבש", "אינו", "נעקר"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev anointedTK (liquid outside : Bool) := liquid || !outside
abbrev overflowSacredRY (liquid fromInside : Bool) := liquid && fromInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 17).take 2 = ["ורבי", "עקיבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 33).take 2 = ["ורבי", "יוסי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 7 = ["מדת", "יבש", "נמשחה", "מבפנים", "ולא", "נמשחה", "מבחוץ"]) ∧
    (anointedTK true o = true ∧ anointedTK false true = false ∧ anointedTK false false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 46).take 6 = ["דלח", "נעקר", "ומגווה", "דמנא", "קא", "אתי"]) ∧
    (overflowSacredRY true true = true ∧ overflowSacredRY false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AnointedMeasuresInsideAndOut
