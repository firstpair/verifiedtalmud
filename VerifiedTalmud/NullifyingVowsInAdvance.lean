import VerifiedTalmud.Catalog
/-! 75a:5–6. The first flag says he ratifies rather than nullifies, the second that we follow Rabbi Eliezer (ben Hyrcanus). Advance ratification says nothing; advance nullification is effective for Rabbi Eliezer and not for the Sages. The first flag says the vow already exists, the second that we follow the Sages. Only what can be ratified can be nullified; a vow not yet made cannot be ratified, so it cannot be nullified. -/
namespace Talmud.NullifyingVowsInAdvance
open Catalog

def paragraph5 : List String := ["מתני׳", "האומר", "לאשתו", "כל", "הנדרים", "שתדורי", "מכאן", "עד", "שאבא", "ממקום", "פלוני", "הרי", "הן", "קיימין", "לא", "אמר", "כלום", "הרי", "הן", "מופרין", "ר'", "אליעזר", "אמר", "מופר", "וחכ\"א", "אינו", "מופר", "אמר", "ר\"א", "אם", "הפר", "נדרים", "שבאו", "לכלל", "איסור", "לא", "יפר", "נדרים", "שלא", "באו", "לכלל", "איסור"]
def paragraph6 : List String := ["אמרו", "לו", "הרי", "הוא", "אומר", "(במדבר", "ל,", "יד)", "אישה", "יקימנו", "ואישה", "יפרנו", "את", "שבא", "לכלל", "הקם", "בא", "לכלל", "הפר", "לא", "בא", "לכלל", "הקם", "לא", "בא", "לכלל", "הפר"]

def words : List String := paragraph5 ++ paragraph6
abbrev advanceEffect (ratify eliezerView : Bool) : Bool := !ratify && eliezerView
abbrev annullable (existsNow rabbisView : Bool) : Bool := existsNow || !rabbisView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 20).take 4 = ["ר'", "אליעזר", "אמר", "מופר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 6 = ["הרי", "הן", "קיימין", "לא", "אמר", "כלום"]) ∧
    (advanceEffect true e = false ∧ advanceEffect false true = true ∧ advanceEffect false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 54).take 7 = ["את", "שבא", "לכלל", "הקם", "בא", "לכלל", "הפר"]) ∧
    (annullable false true = false ∧ annullable true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NullifyingVowsInAdvance
