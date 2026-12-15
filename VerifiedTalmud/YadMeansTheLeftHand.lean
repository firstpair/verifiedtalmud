import VerifiedTalmud.Catalog
/-! 36b:11. Codes: 0 left, 1 right. Plain yad is the left hand; the right is called yamin. Isaiah 48:13, Judges 5:26 and Psalms 74:11: three. -/
namespace Talmud.YadMeansTheLeftHand
open Catalog

def words : List String := ["ת\"ר", "ידך", "זו", "שמאל", "אתה", "אומר", "שמאל", "או", "אינו", "אלא", "ימין", "תלמוד", "לומר", "(ישעיהו", "מח,", "יג)", "אף", "ידי", "יסדה", "ארץ", "וימיני", "טפחה", "שמים", "ואומר", "(שופטים", "ה,", "כו)", "ידה", "ליתד", "תשלחנה", "וימינה", "להלמות", "עמלים", "ואומר", "(תהלים", "עד,", "יא)", "למה", "תשיב", "ידך", "וימינך", "מקרב", "חיקך", "כלה"]

abbrev side (sayYad sayYamin : Bool) : Nat := if sayYamin then 1 else if sayYad then 0 else 2
abbrev versesCited : Nat := 3

theorem textualCase  :
    ((words.drop 1).take 3 = ["ידך", "זו", "שמאל"]) ∧
    (side true false = 0 ∧ side false true = 1 ∧ side true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 8 = ["ואומר", "(תהלים", "עד,", "יא)", "למה", "תשיב", "ידך", "וימינך"]) ∧
    (versesCited = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YadMeansTheLeftHand
