import VerifiedTalmud.Catalog
/-! 77a:7–8. He places them all above and regards the sin-offering flesh as wood; the Sages let their form decay and burn them. Rabbi Eliezer of the mishna is Rabbi Eliezer ben Hyrcanus. “For a pleasing odor” you may not raise them, but you may raise them as wood. -/
namespace Talmud.SinOfferingLimbsAsWood
open Catalog

def paragraph7 : List String := ["מתני׳", "איברי", "חטאת", "שנתערבו", "באיברי", "עולה", "ר'", "אליעזר", "אומר", "יתן", "למעלה", "ורואה", "אני", "את", "בשר", "החטאת", "מלמעלה", "כאילו", "הן", "עצים", "וחכמים", "אומרים", "תעובר", "צורתן", "ויצאו", "לבית", "השריפה:"]
def paragraph8 : List String := ["גמ׳", "מ\"ט", "דרבי", "אליעזר", "אמר", "קרא", "(ויקרא", "ב,", "יב)", "ואל", "המזבח", "לא", "יעלו", "לריח", "ניחוח", "לריח", "ניחוח", "אי", "אתה", "מעלה", "אבל", "אתה", "מעלה", "לשם", "עצים"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayRaise (pleasingOdor asWood : Bool) : Bool := !pleasingOdor && asWood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 3 = ["ר'", "אליעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 9 = ["ורואה", "אני", "את", "בשר", "החטאת", "מלמעלה", "כאילו", "הן", "עצים"]) ∧
    (mayRaise false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 42).take 5 = ["לריח", "ניחוח", "אי", "אתה", "מעלה"]) ∧
    (mayRaise true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SinOfferingLimbsAsWood
