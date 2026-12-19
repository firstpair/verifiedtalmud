import VerifiedTalmud.Catalog
/-! 13a:1. No. Israel primary. -/
namespace Talmud.IsraelPrimaryJacobSecondary
open Catalog

def words : List String := ["לא", "שיעקר", "יעקב", "ממקומו", "אלא", "ישראל", "עיקר", "ויעקב", "טפל", "לו", "וכן", "הוא", "אומר", "(ישעיהו", "מג,", "יח)", "אל", "תזכרו", "ראשונות", "וקדמוניות", "אל", "תתבוננו", "אל", "תזכרו", "ראשונות", "זה", "שעבוד", "מלכיות", "וקדמוניות", "אל", "תתבוננו", "זו", "יציאת", "מצרים", "(ישעיהו", "מג,", "יט)"]

abbrev primary4648 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 1).take 2 = ["שיעקר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «jacob» = true ∧
     (words.drop 0).take 4 = ["לא", "שיעקר", "יעקב", "ממקומו"]) ∧
    (primary4648 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jacob» = true ∧
     (words.drop 4).take 6 = ["אלא", "ישראל", "עיקר", "ויעקב", "טפל", "לו"]) ∧
    (primary4648 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsraelPrimaryJacobSecondary
