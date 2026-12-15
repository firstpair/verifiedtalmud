import VerifiedTalmud.Catalog
/-! 101b:4–7. Use elapsed time after consumption. Immediate enjoyment models food or dye, delayed enjoyment models ordinary firewood here. Contrast coincident use with any positive delay. Leave the legal resolution to the continuation. -/
namespace Talmud.RavasTestOfSimultaneousBenefit
open Catalog

def paragraph4 : List String := ["רבא", "רמי", "תנן", "ממין", "הצובעין", "ספיחי", "סטים", "וקוצה", "יש", "להן", "שביעית", "ולדמיהן", "שביעית", "יש", "להן", "ביעור", "ולדמיהן", "ביעור", "אלמא", "עצים", "יש", "בהן", "משום", "קדושת", "שביעית"]
def paragraph5 : List String := ["ורמינהי", "עלי", "קנים", "ועלי", "גפנים", "שגיבבן", "בחבא", "על", "פני", "השדה", "לקטן", "לאכילה", "יש", "בהן", "משום", "קדושת", "שביעית", "לעצים", "אין", "בהן", "משום", "קדושת", "שביעית"]
def paragraph6 : List String := ["ומשני", "אמר", "קרא", "(ויקרא", "הכ,", "ו)", "לאכלה", "במי", "שהנאתו", "וביעורו", "שוין", "יצאו", "עצים", "שהנאתן", "אחר", "ביעורן"]
def paragraph7 : List String := ["והא", "איכא", "עצים", "דמשחן", "דהנאתן", "וביעורן", "שוין"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev simultaneous (benefit consumed : Nat) := benefit = consumed
abbrev passes (delay : Nat) := simultaneous (1 + delay) 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["רבא", "רמי"] ∧
     (words.drop 35).take 10 = ["לקטן", "לאכילה", "יש", "בהן", "משום", "קדושת", "שביעית", "לעצים", "אין", "בהן"] ∧
     (words.drop 55).take 4 = ["במי", "שהנאתו", "וביעורו", "שוין"]) ∧
    (passes d ↔ d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold passes simultaneous
  omega

theorem consequence (d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 59).take 5 = ["יצאו", "עצים", "שהנאתן", "אחר", "ביעורן"] ∧
     (words.drop 64).take 7 = ["והא", "איכא", "עצים", "דמשחן", "דהנאתן", "וביעורן", "שוין"]) ∧
    (0 < d → passes 0 ∧ ¬ passes d) := by
  refine ⟨by decide, ?_⟩
  unfold passes simultaneous
  omega

end Talmud.RavasTestOfSimultaneousBenefit
