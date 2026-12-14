import VerifiedTalmud.Catalog
/-! 110a:14–15. Whether one brings much or little, it is pleasing provided his heart is directed to Heaven. The laborer’s sleep is sweet whether he eats little or much: what counts is the labor, not the amount. -/
namespace Talmud.MuchOrLittleWithIntent
open Catalog

def paragraph14 : List String := ["מתני׳", "נאמר", "בעולת", "בהמה", "(ויקרא", "א,", "ט)", "אשה", "ריח", "ניחוח", "ובעולת", "עוף", "(ויקרא", "א,", "ט)", "אשה", "ריח", "ניחוח", "ובמנחה", "(ויקרא", "ב,", "ב)", "אשה", "ריח", "ניחוח", "לומר", "לך", "אחד", "המרבה", "ואחד", "הממעיט", "ובלבד", "שיכוין", "לבו", "לשמים:"]
def paragraph15 : List String := ["גמ׳", "אמר", "ר'", "זירא", "מאי", "קראה", "(קהלת", "ה,", "יא)", "מתוקה", "שנת", "העובד", "אם", "מעט", "ואם", "הרבה", "יאכל"]

def words : List String := paragraph14 ++ paragraph15
abbrev pleasing (bringsMuch heartToHeaven : Bool) := heartToHeaven
abbrev sweetSleep (eatsMuch works : Bool) := works

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 38).take 1 = ["זירא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 27).take 7 = ["אחד", "המרבה", "ואחד", "הממעיט", "ובלבד", "שיכוין", "לבו"]) ∧
    (pleasing m true = true ∧ pleasing m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 44).take 8 = ["מתוקה", "שנת", "העובד", "אם", "מעט", "ואם", "הרבה", "יאכל"]) ∧
    (sweetSleep e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MuchOrLittleWithIntent
