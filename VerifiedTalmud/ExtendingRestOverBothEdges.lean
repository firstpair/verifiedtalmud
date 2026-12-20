import VerifiedTalmud.Catalog
/-! 9a:2. Rabbi Akiva reads plowing before and harvest after the seventh year as extending its restrictions. Compare covering either boundary with covering only the approach. For Rabbi Yishmael’s alternative derivation take lengths in any fixed units. Fasting begins during daylight and the further clause adds time at departure. The text need not specify either duration for this comparison. -/
namespace Talmud.ExtendingRestOverBothEdges
open Catalog

def words : List String := ["ודמוסיפין", "מחול", "על", "קדש", "מנלן"]
def context9ap3 : List String := ["דתניא", "(שמות", "לד,", "כא)", "בחריש", "ובקציר", "תשבות", "ר\"ע", "אומר", "אינו", "צריך", "לומר", "חריש", "וקציר", "של", "שביעית", "שהרי", "כבר", "נאמר", "(ויקרא", "כה,", "ד)", "שדך", "לא", "תזרע", "וגו'", "אלא", "חריש", "של", "ערב", "שביעית", "הנכנס", "לשביעית", "וקציר", "של", "שביעית", "היוצא", "למוצאי", "שביעית"]
def context9ap4 : List String := ["ר'", "ישמעאל", "אומר", "מה", "חריש", "רשות", "אף", "קציר", "רשות", "יצא", "קציר", "העומר", "שהוא", "מצוה"]
def context9ap5 : List String := ["ורבי", "ישמעאל", "מוסיפין", "מחול", "על", "קדש", "מנ\"ל", "נפקא", "ליה", "מדתניא", "(ויקרא", "כג,", "לב)", "ועניתם", "את", "נפשותיכם", "בתשעה", "יכול", "בתשעה", "תלמוד", "לומר", "בערב", "אי", "בערב", "יכול", "משתחשך", "ת\"ל", "בתשעה", "הא", "כיצד", "מתחיל", "ומתענה", "מבעוד", "יום", "מלמד", "שמוסיפין", "מחול", "על", "קדש"]
def context9ap6 : List String := ["אין", "לי", "אלא", "בכניסתו", "ביציאתו", "מנין", "ת\"ל", "(ויקרא", "כג,", "לב)", "מערב", "עד", "ערב"]
def context9ap7 : List String := ["אין", "לי", "אלא", "יוה\"כ", "שבתות", "מנין", "ת\"ל", "תשבתו", "ימים", "טובים", "מנין", "ת\"ל", "שבתכם", "הא", "כיצד", "כל", "מקום", "שיש", "בו", "שבות", "מוסיפין", "מחול", "על", "קדש"]


def extent (lead core extra : Nat) := lead + core + extra
def crosses (before after : Bool) := before || after

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context9ap3.drop 7).take 2 = ["ר\"ע", "אומר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context9ap4.drop 1).take 2 = ["ישמעאל", "אומר"]) else
  false

theorem twoOperations (b a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (context9ap3.drop 27).take 12 = ["חריש", "של", "ערב", "שביעית", "הנכנס", "לשביעית", "וקציר", "של", "שביעית", "היוצא", "למוצאי", "שביעית"] ∧
     (words.drop 0).take 4 = ["ודמוסיפין", "מחול", "על", "קדש"]) ∧
    (crosses b a ≠ b ↔ b = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem twoEdges (a b c : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context9ap5.drop 30).take 4 = ["מתחיל", "ומתענה", "מבעוד", "יום"] ∧
     (context9ap6.drop 10).take 3 = ["מערב", "עד", "ערב"] ∧
     (context9ap7.drop 15).take 9 = ["כל", "מקום", "שיש", "בו", "שבות", "מוסיפין", "מחול", "על", "קדש"] ∧
     (words.drop 4).take 1 = ["מנלן"]) ∧
    ((extent a c b > extent a c 0 ∧ extent a c b > extent 0 c b) ↔ 0 < a ∧ 0 < b) := by
  refine ⟨by decide, ?_⟩
  unfold extent
  omega

end Talmud.ExtendingRestOverBothEdges
