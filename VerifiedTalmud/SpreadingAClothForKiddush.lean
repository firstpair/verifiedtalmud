import VerifiedTalmud.Catalog
/-! 100b:1–2. The first flag marks a table already brought, the second a cloth spread over the bread. One need not remove the table; one interrupts by spreading a cloth. He spread a cloth and recited kiddush; a baraita teaches that the table is brought only after kiddush, and if it was brought one spreads a cloth. -/
namespace Talmud.SpreadingAClothForKiddush
open Catalog

def paragraph1 : List String := ["כך", "מפסיקין", "להבדלה", "מאי", "מפסיקין", "לאו", "לעקירת", "שולחן", "לא", "למפה"]
def paragraph2 : List String := ["רבה", "בר", "רב", "הונא", "איקלע", "לבי", "ריש", "גלותא", "אייתו", "תכא", "קמיה", "פרס", "מפה", "וקידש", "תניא", "נמי", "הכי", "(ושוין)", "שאין", "מביאין", "את", "השולחן", "אלא", "אם", "כן", "קידש", "ואם", "הביא", "פורס", "מפה", "ומקדש"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayRecite (tableBrought clothSpread : Bool) : Bool := !tableBrought || clothSpread

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 10).take 5 = ["רבה", "בר", "רב", "הונא", "איקלע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 5).take 5 = ["לאו", "לעקירת", "שולחן", "לא", "למפה"]) ∧
    (mayRecite true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 21).take 3 = ["פרס", "מפה", "וקידש"]) ∧
    (mayRecite false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SpreadingAClothForKiddush
