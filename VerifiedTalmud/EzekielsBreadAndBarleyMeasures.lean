import VerifiedTalmud.Catalog
/-! 81a:15–16. Rav Pappa: it was roasted in human excrement; the flags mark bread and roasting in excrement. Rav Ḥisda reads seorim as small measures; Rav Pappa reads it as kneading like barley bread and not like wheat. -/
namespace Talmud.EzekielsBreadAndBarleyMeasures
open Catalog

def paragraph15 : List String := ["רב", "פפא", "אמר", "ההיא", "צלויה", "בצואת", "האדם", "הואי", "דכתיב", "(יחזקאל", "ד,", "יב)", "והיא", "בגללי", "צאת", "האדם", "תעגנה", "לעיניהם"]
def paragraph16 : List String := ["מאי", "ועוגת", "שעורים", "תאכלנה", "אמר", "רב", "חסדא", "לשיעורים", "רב", "פפא", "אמר", "עריבתה", "כעריבת", "שעורים", "ולא", "כעריבת", "חטים:"]

def words : List String := paragraph15 ++ paragraph16
abbrev acceptable (bread roastedInExcrement : Bool) : Bool := bread && !roastedInExcrement
abbrev readsSeorim (p : Person) : String := if p = «rav-chisda» then "small measures" else if p = «rav-pappa» then "kneaded like barley" else "none"

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rav-chisda» then decide ((words.drop 23).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 3).take 5 = ["ההיא", "צלויה", "בצואת", "האדם", "הואי"]) ∧
    (acceptable b true = false ∧ acceptable true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 22).take 4 = ["אמר", "רב", "חסדא", "לשיעורים"]) ∧
    (readsSeorim «rav-chisda» = "small measures" ∧ readsSeorim «rav-pappa» = "kneaded like barley") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EzekielsBreadAndBarleyMeasures
