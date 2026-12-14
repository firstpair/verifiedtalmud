import VerifiedTalmud.Catalog
/-! 51b:1–2. When he says: I owe your father a hundred and paid half; flags: Rabbi Eliezer ben Yaakov’s view, a partial admission. Rabbi Eliezer ben Yaakov is left unnamed, since the catalog has two Tannaim of that name. He is like one who returns a lost item and is exempt. -/
namespace Talmud.DebtorWhoAdmitsPayingPart
open Catalog

def paragraph1 : List String := ["הוא", "דאמר", "כרבי", "אליעזר", "בן", "יעקב", "דתניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "פעמים", "שאדם", "נשבע", "על", "טענת", "עצמו", "כיצד", "מנה", "לאביך", "בידי", "והאכלתיו", "פרס", "הרי", "זה", "נשבע", "וזה", "הוא", "שנשבע", "על", "טענת", "עצמו"]
def paragraph2 : List String := ["וחכ\"א", "אינו", "אלא", "כמשיב", "אבידה", "ופטור"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustSwear (eliezerView admitsPart : Bool) : Bool := eliezerView && admitsPart

theorem textualCase (a : Bool) :
    ((words.drop 19).take 8 = ["מנה", "לאביך", "בידי", "והאכלתיו", "פרס", "הרי", "זה", "נשבע"]) ∧
    (mustSwear true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 34).take 5 = ["אינו", "אלא", "כמשיב", "אבידה", "ופטור"]) ∧
    (mustSwear false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DebtorWhoAdmitsPayingPart
