import VerifiedTalmud.Catalog
/-! 28a:6–9. The first flag marks a cut gullet, the second a cut windpipe, the third Rav Adda bar Ahava’s view. He requires the gullet; the other Amora, written ר"נ (Rav Naḥman), accepts either; the abbreviation is not resolved here. Rav Adda bar Ahava, who disputes Rav Naḥman, is taken as the first of that name. Because the windpipe tends to slip out of place, not because only the gullet may be cut; cutting the gullet is valid on both views. -/
namespace Talmud.GulletWithoutWindpipe
open Catalog

def paragraph6 : List String := ["אחד", "בעוף:", "איתמר", "ר\"נ", "אמר", "או", "וושט", "או", "קנה", "רב", "אדא", "בר", "אהבה", "אמר", "וושט", "ולא", "קנה", "ר\"נ", "אמר", "או", "וושט", "או", "קנה", "אחד", "קתני", "אחד", "כל", "דהו", "רב", "אדא", "בר", "אהבה", "אמר", "וושט", "ולא", "קנה", "מאי", "אחד", "מיוחד"]
def paragraph7 : List String := ["(סימן", "שחט", "חצאין", "גרגרת", "פגימה", "דחטאת", "העוף)"]
def paragraph8 : List String := ["מיתיבי", "שחט", "את", "הוושט", "ואחר", "כך", "נשמטה", "הגרגרת", "כשרה", "נשמטה", "הגרגרת", "ואח\"כ", "שחט", "את", "הוושט", "פסולה", "שחט", "את", "הוושט", "ונמצאת", "גרגרת", "שמוטה", "ואינו", "יודע", "אם", "קודם", "שחיטה", "נשמטה", "אם", "לאחר", "שחיטה", "נשמטה", "זה", "היה", "מעשה", "ואמרו", "כל", "ספק", "בשחיטה", "פסולה", "ואילו", "שחיטה", "בגרגרת", "לא", "קתני"]
def paragraph9 : List String := ["משום", "דגרגרת", "עבידא", "לאישתמוטי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev valid (gullet windpipe byAdda : Bool) := gullet || (windpipe && !byAdda)

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 9).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (g w : Bool) :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 14).take 3 = ["וושט", "ולא", "קנה"]) ∧
    (valid g w true = g ∧ valid false true false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases w <;> decide

theorem consequence (w a : Bool) :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 91).take 4 = ["משום", "דגרגרת", "עבידא", "לאישתמוטי"]) ∧
    (valid true w a = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.GulletWithoutWindpipe
