import VerifiedTalmud.Catalog
/-! 11b:1–3. For the daughter in this case, track derivability by the cited chain only. Hena transfers the prohibition. Zima supplies the additional penalty inference once the prohibition has been transferred. -/
namespace Talmud.TwoVerbalAnalogiesForTheDaughter
open Catalog

def paragraph1 : List String := ["לבתו", "מאנוסתו", "דלא", "כתיבא"]
def paragraph2 : List String := ["דאמר", "רבא", "אמר", "לי", "ר'", "יצחק", "בר", "אבדימי", "אתיא", "הנה", "הנה"]
def paragraph3 : List String := ["אתיא", "זימה", "זימה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev derivedRules (hena zima : Bool) := (hena,hena && zima)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 2 = ["דאמר", "רבא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 8).take 4 = ["ר'", "יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (h z : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 0).take 4 = ["לבתו", "מאנוסתו", "דלא", "כתיבא"] ∧
     (words.drop 4).take 11 = ["דאמר", "רבא", "אמר", "לי", "ר'", "יצחק", "בר", "אבדימי", "אתיא", "הנה", "הנה"]) ∧
    ((derivedRules h z).1 = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases z <;> decide

theorem consequence (h z : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 12).take 3 = ["אתיא", "הנה", "הנה"] ∧
     (words.drop 15).take 3 = ["אתיא", "זימה", "זימה:"]) ∧
    (derivedRules h z = (true,false) ↔ h = true ∧ z = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases z <;> decide

end Talmud.TwoVerbalAnalogiesForTheDaughter
