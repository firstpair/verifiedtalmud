import VerifiedTalmud.Catalog
/-! 95b:1–3. The first flag marks a married woman, the second that the husband who forbids her is alive and married to her; the one who forbids her does not forbid her all his days. Abba Ḥanan’s source, “Rabbi Elazar”, is left unnamed. Her own intercourse forbids her to her husband; her sister’s does not. -/
namespace Talmud.HerIntercourseForbidsHer
open Catalog

def paragraph1 : List String := ["אלא", "אמר", "רבא", "אשת", "איש", "וכן", "כי", "אתא", "רבין", "א\"ר", "יוחנן", "אשת", "איש", "ומאי", "קרי", "לה", "איסור", "קל", "שאין", "האוסרה", "אוסרה", "כל", "ימיו", "תניא", "נמי", "הכי", "אבא", "חנן", "אמר", "משום", "רבי", "אלעזר", "אשת", "איש"]
def paragraph2 : List String := ["ומה", "במקום", "הבא", "על", "איסור", "קל", "שאין", "האוסרה", "אוסרה", "כל", "ימיו", "נאסר", "האוסר", "הבא", "על", "איסור", "חמור", "שהאוסרה", "אוסרה", "כל", "ימיו", "אינו", "דין", "שנאסר", "האוסרה"]
def paragraph3 : List String := ["ת\"ל", "אותה", "אותה", "שכיבתה", "אוסרתה", "ואין", "שכיבת", "אחותה", "אוסרתה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev forbiddenByAct (ownAct sistersAct : Bool) : Bool := ownAct
abbrev lightProhibition (married husbandsLife : Bool) : Bool := married && husbandsLife

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «ravin» then decide ((words.drop 8).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  if p = «abba-hanan» then decide ((words.drop 26).take 2 = ["אבא", "חנן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abba-hanan» = true ∧
     (words.drop 13).take 5 = ["ומאי", "קרי", "לה", "איסור", "קל"]) ∧
    (lightProhibition true true = true ∧ lightProhibition true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abba-hanan» = true ∧
     (words.drop 61).take 6 = ["אותה", "שכיבתה", "אוסרתה", "ואין", "שכיבת", "אחותה"]) ∧
    (forbiddenByAct true false = true ∧ forbiddenByAct false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HerIntercourseForbidsHer
