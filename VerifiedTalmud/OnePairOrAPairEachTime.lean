import VerifiedTalmud.Catalog
/-! 16b:1–2. Compare the cloth arrangements alone, excluding the alternative involving lamplight. Zero uses require no cloths in this count. The concern is that later evidence might obscure earlier evidence. Count cloths without assessing that possibility. -/
namespace Talmud.OnePairOrAPairEachTime
open Catalog

def paragraph1 : List String := ["גמ׳", "ת\"ר", "אע\"פ", "שאמרו", "המשמש", "מטתו", "לאור", "הנר", "הרי", "זה", "מגונה", "בש\"א", "צריכה", "שני", "עדים", "על", "כל", "תשמיש", "או", "תשמש", "לאור", "הנר", "ובה\"א", "דיה", "בשני", "עדים", "כל", "הלילה"]
def paragraph2 : List String := ["תניא", "אמרו", "להם", "ב\"ש", "לב\"ה", "לדבריכם", "ליחוש", "שמא", "תראה", "טיפת", "דם", "כחרדל", "בביאה", "ראשונה", "ותחפנה", "שכבת", "זרע", "בביאה", "שניה"]

def words : List String := paragraph1 ++ paragraph2
abbrev perAct (n : Nat) := 2*n
abbrev perNight (n : Nat) := if n = 0 then 0 else 2

theorem textualCase (n : Nat) :
    ((words.drop 11).take 7 = ["בש\"א", "צריכה", "שני", "עדים", "על", "כל", "תשמיש"] ∧
     (words.drop 22).take 6 = ["ובה\"א", "דיה", "בשני", "עדים", "כל", "הלילה"]) ∧
    (perAct n > perNight n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold perAct perNight; split <;> omega

theorem consequence  :
    ((words.drop 34).take 8 = ["ליחוש", "שמא", "תראה", "טיפת", "דם", "כחרדל", "בביאה", "ראשונה"] ∧
     (words.drop 45).take 2 = ["בביאה", "שניה"]) ∧
    (perAct 2 - perNight 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnePairOrAPairEachTime
