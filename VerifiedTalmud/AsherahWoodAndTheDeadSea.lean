import VerifiedTalmud.Catalog
/-! 27a:3–5. The first flag says the ruling follows Rabbi Eliezer, the second that the value of the benefit was cast into the Dead Sea. The Rabbis forbid the bread and the whole mixture; Rabbi Eliezer permits it once the value is destroyed. The first flag says the prohibition is idolatry, the second that it is another prohibition of the Torah. The baraita says Rabbi Eliezer applied it to all prohibitions of the Torah, not only to idolatry, which is more severe. -/
namespace Talmud.AsherahWoodAndTheDeadSea
open Catalog

def paragraph3 : List String := ["אלא", "ר'", "אליעזר", "דעצי", "אשירה", "דתנן", "נטל", "הימנה", "עצים", "אסורין", "בהנאה", "הסיק", "בהן", "את", "התנור", "חדש", "יותץ", "ישן", "יוצן"]
def paragraph4 : List String := ["אפה", "בו", "את", "הפת", "אסורין", "בהנאה", "נתערבה", "באחרות", "ואחרות", "באחרות", "כולן", "אסורין", "בהנאה", "רבי", "אליעזר", "אומר", "יוליך", "הנאה", "לים", "המלח", "(אמר)", "לו", "אין", "פדיון", "לע\"ז"]
def paragraph5 : List String := ["אימור", "דשמעת", "ליה", "לר'", "אליעזר", "בע\"ז", "דחמיר", "איסורה", "בשאר", "איסורין", "שבתורה", "מי", "שמעת", "ליה", "אלא", "אם", "כן", "אמאן", "תרמייה", "ועוד", "הא", "תניא", "בהדיא", "וכן", "היה", "ר'", "אליעזר", "אוסר", "בכל", "איסורין", "שבתורה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev permittedAfter (followsEliezer valueDestroyed : Bool) : Bool := followsEliezer && valueDestroyed
abbrev eliezerRule (idolatry otherProhibition : Bool) : Bool := idolatry || otherProhibition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 32).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (e v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 7 = ["רבי", "אליעזר", "אומר", "יוליך", "הנאה", "לים", "המלח"]) ∧
    (permittedAfter e v = true ↔ e = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases v <;> decide

theorem consequence (i o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 67).take 8 = ["וכן", "היה", "ר'", "אליעזר", "אוסר", "בכל", "איסורין", "שבתורה"]) ∧
    (eliezerRule false true = true ∧ eliezerRule i o = (i || o)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

end Talmud.AsherahWoodAndTheDeadSea
