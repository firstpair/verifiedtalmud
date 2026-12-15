import VerifiedTalmud.Catalog
/-! 25b:8–9. Ben Katin made twelve spigots so that the twelve priests occupied with the daily offering could sanctify their hands and feet at once. If the slaughterer also collected the blood there would be thirteen priests; so the one who sprinkles collects. -/
namespace Talmud.TwelveSpigotsOfBenQatin
open Catalog

def paragraph8 : List String := ["ת\"ש", "בן", "קטין", "עשה", "י\"ב", "דד", "לכיור", "כדי", "שיהיו", "י\"ב", "אחיו", "הכהנים", "העסוקין", "בתמיד", "מקדשין", "ידיהן", "ורגליהן", "בבת", "אחת"]
def paragraph9 : List String := ["ואי", "סלקא", "דעתך", "שוחט", "מקבל", "תליסר", "הוי", "אלא", "לאו", "ש\"מ", "זורק", "מקבל", "שמע", "מינה"]

def words : List String := paragraph8 ++ paragraph9
abbrev priestsAtLaver (slaughtererCollects : Bool) : Nat := if slaughtererCollects then 13 else 12

def inPassage (p : Person) : Bool :=
  if p = «ben-qatin» then decide ((words.drop 1).take 3 = ["בן", "קטין", "עשה"]) else
  false

theorem textualCase  :
    (inPassage «ben-qatin» = true ∧
     (words.drop 1).take 6 = ["בן", "קטין", "עשה", "י\"ב", "דד", "לכיור"]) ∧
    (priestsAtLaver false = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ben-qatin» = true ∧
     (words.drop 19).take 7 = ["ואי", "סלקא", "דעתך", "שוחט", "מקבל", "תליסר", "הוי"]) ∧
    (priestsAtLaver true = 13) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwelveSpigotsOfBenQatin
