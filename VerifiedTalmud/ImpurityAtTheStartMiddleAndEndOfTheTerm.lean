import VerifiedTalmud.Catalog
/-! 19b:1–3. The first flag marks one who vowed while impure, the second Rabbi Eliezer’s view. Rava reads “for his naziriteship was impure” as saying the vow takes effect even while he is impure; the abbreviated Rabbi Eliezer is not modeled. Days are numbered from one to a hundred. On the first day there are no prior days and on the last there are no later days, so only impurity in between, as on the ninety-ninth, voids them. -/
namespace Talmud.ImpurityAtTheStartMiddleAndEndOfTheTerm
open Catalog

def paragraph1 : List String := ["אמר", "רבא", "מ\"ט", "דר\"א", "אמר", "קרא", "(במדבר", "ו,", "יב)", "כי", "טמא", "נזרו", "משום", "דבטומאה", "נזר"]
def paragraph2 : List String := ["איתיביה", "אביי", "הריני", "נזיר", "מאה", "יום", "ונטמא", "בתחלת", "מאה", "יכול", "יהא", "סותר", "ת\"ל", "והימים", "הראשונים", "יפלו", "עד", "שיהו", "לו", "ימים", "ראשונים", "וזה", "אין", "לו", "ראשונים"]
def paragraph3 : List String := ["נטמא", "בסוף", "מאה", "יכול", "יהא", "סותר", "ת\"ל", "והימים", "הראשונים", "יפלו", "מכלל", "דאיכא", "אחרונים", "וזה", "אין", "לו", "אחרונים", "נטמא", "ביום", "מאה", "חסר", "אחת", "יכול", "לא", "יהא", "סותר", "ת\"ל", "והימים", "הראשונים", "יפלו", "מכלל", "דאיכא", "אחרונים", "וזה", "יש", "לו", "ראשונים", "ואחרונים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev takesEffect (impureAtVow eliezerView : Bool) := !impureAtVow || eliezerView
abbrev voids (d : Nat) : Bool := decide (1 < d) && decide (d < 100)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 15).take 2 = ["איתיביה", "אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 3 = ["כי", "טמא", "נזרו"]) ∧
    (takesEffect true true = true ∧ takesEffect false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 57).take 5 = ["נטמא", "ביום", "מאה", "חסר", "אחת"]) ∧
    (voids 99 = true ∧ voids 1 = false ∧ voids 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityAtTheStartMiddleAndEndOfTheTerm
