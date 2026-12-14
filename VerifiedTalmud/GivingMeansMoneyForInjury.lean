import VerifiedTalmud.Catalog
/-! 84a:5–6. The first flag marks the verb of giving, the second that the verse is superfluous. The school of Rabbi Yishmael reads giving as money; Rabbi Yishmael is taken as Rabbi Yishmael ben Elisha, whose school is meant. The flags are as before. The school interprets only the superfluous clause, “so shall it be given to him”; the clause about inflicting a blemish is written only alongside it, so it teaches nothing of its own. -/
namespace Talmud.GivingMeansMoneyForInjury
open Catalog

def paragraph5 : List String := ["דבי", "רבי", "ישמעאל", "תנא", "אמר", "קרא", "(ויקרא", "כד,", "כ)", "כן", "ינתן", "בו", "ואין", "נתינה", "אלא", "ממון", "אלא", "מעתה", "(ויקרא", "כד,", "כ)", "כאשר", "יתן", "מום", "באדם", "הכי", "נמי", "דממון", "הוא"]
def paragraph6 : List String := ["אמרי", "דבי", "רבי", "ישמעאל", "קרא", "יתירא", "דרשי", "מכדי", "כתיב", "(ויקרא", "כד,", "יט)", "ואיש", "כי", "יתן", "מום", "בעמיתו", "כאשר", "עשה", "כן", "יעשה", "לו", "כן", "ינתן", "בו", "למה", "לי", "ש\"מ", "ממון", "כאשר", "יתן", "מום", "באדם", "למה", "לי", "איידי", "דבעי", "מיכתב", "כן", "ינתן", "בו", "כתב", "נמי", "כאשר", "יתן", "מום", "באדם"]

def words : List String := paragraph5 ++ paragraph6
abbrev isMoney (usesGive superfluous : Bool) := usesGive && superfluous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 4 = ["ואין", "נתינה", "אלא", "ממון"]) ∧
    (isMoney true true = true ∧ isMoney false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 33).take 3 = ["קרא", "יתירא", "דרשי"]) ∧
    (isMoney true false = false ∧ isMoney true true = true ∧ isMoney u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.GivingMeansMoneyForInjury
