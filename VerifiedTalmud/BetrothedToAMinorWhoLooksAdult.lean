import VerifiedTalmud.Catalog
/-! 89b:1–2. The flags mark that the father has minor sons and that the son was not specified. Then people say the Sages found it was a minor’s betrothal. The flags mark that the boy is an adult and that he looks like one. A developed body does not make him an adult. -/
namespace Talmud.BetrothedToAMinorWhoLooksAdult
open Catalog

def paragraph1 : List String := ["לחד", "מבני", "פלניא", "אמר", "רבא", "אפי'", "למאן", "דאמר", "לא", "מבטלינן", "קלא", "בהא", "מבטלינן", "קלא", "מימר", "אמרי", "עיינו", "בהו", "רבנן", "בקידושי", "וקידושי", "קטן", "הוו"]
def paragraph2 : List String := ["ההיא", "דנפק", "עלה", "קלא", "דאיקדשה", "לקטן", "הנראה", "כגדול", "א\"ל", "רב", "מרדכי", "לרב", "אשי", "הוה", "עובדא", "ואמרו", "עדיין", "לא", "הגיע", "לפלגות", "ראובן", "שנאמר", "(שופטים", "ה,", "טז)", "לפלגות", "ראובן", "גדולים", "חקרי", "לב:"]

def words : List String := paragraph1 ++ paragraph2
abbrev suppressRumor (hasMinorSons unspecified : Bool) : Bool := hasMinorSons && unspecified
abbrev betrothalValid (adult looksAdult : Bool) : Bool := adult

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 4 = ["אמר", "רבא", "אפי'", "למאן"]) else
  if p = «rav-mordekhai» then decide ((words.drop 31).take 5 = ["א\"ל", "רב", "מרדכי", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 4 = ["מרדכי", "לרב", "אשי", "הוה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 3 = ["בהא", "מבטלינן", "קלא"]) ∧
    (suppressRumor true true = true ∧ suppressRumor false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 5 = ["עדיין", "לא", "הגיע", "לפלגות", "ראובן"]) ∧
    (betrothalValid false true = false ∧ betrothalValid true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BetrothedToAMinorWhoLooksAdult
