import VerifiedTalmud.Catalog
/-! 19b:8–10. View 0 is the first Tanna, view 1 Rabbi Shimon; the flag marks intercourse or ḥalitza with one of them. For Rabbi Shimon that act exempts her rival wife. The first flag marks levirate betrothal before the brother’s birth, the second the birth first. Where the brother was born first, Rabbi Shimon does not disagree. -/
namespace Talmud.BetrothalBeforeTheBrotherWasBorn
open Catalog

def paragraph8 : List String := ["במאי", "קמיפלגי", "מר", "סבר", "מילי", "דיבמה", "ממילי", "דיבמה", "הוה", "ליה", "למילף", "ומר", "סבר", "מילי", "דקדושין", "ממילי", "דקדושין", "הוה", "ליה", "למילף"]
def paragraph9 : List String := ["עשה", "בה", "מאמר", "ואח\"כ", "נולד", "לו", "אח", "או", "שנולד", "לו", "אח", "ואח\"כ", "עשה", "בה", "מאמר", "ומת", "ראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "ושניה", "חולצת", "ולא", "מתייבמת", "ר\"ש", "אומר", "ביאתה", "או", "חליצתה", "של", "אחת", "מהן", "פוטרת", "צרתה"]
def paragraph10 : List String := ["ר\"ש", "אהייא", "קאי", "אילימא", "אנולד", "לו", "אח", "ואח\"כ", "עשה", "בה", "מאמר", "הא", "אמרת", "בנולד", "ולבסוף", "ייבם", "לא", "פליג", "ר\"ש", "אלא", "אעשה", "בה", "מאמר", "ואח\"כ", "נולד", "לו", "אח"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev exemptsRival (view : Nat) (withOne : Bool) : Bool := decide (view = 1) && withOne
abbrev disputes (betrothedFirst bornFirst : Bool) : Bool := betrothedFirst && !bornFirst

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 48).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 50).take 8 = ["ביאתה", "או", "חליצתה", "של", "אחת", "מהן", "פוטרת", "צרתה"]) ∧
    (exemptsRival 1 o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 71).take 6 = ["בנולד", "ולבסוף", "ייבם", "לא", "פליג", "ר\"ש"]) ∧
    (disputes b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BetrothalBeforeTheBrotherWasBorn
