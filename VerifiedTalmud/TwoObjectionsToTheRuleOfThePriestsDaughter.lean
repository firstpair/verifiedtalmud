import VerifiedTalmud.Catalog
/-! 74b:7. Rav Natan bar Hoshaya at 74b:5 permits marriage with those of flawed lineage whenever a priest may not marry the daughter. The first flag records the priest’s prohibition and the second permission to marry them. The second objection reads the rule as also excluding everyone a priest may marry. The daughter of a convert and an Israelite woman is a counterexample. -/
namespace Talmud.TwoObjectionsToTheRuleOfThePriestsDaughter
open Catalog

def words : List String := ["והרי", "חלל", "שנשא", "חללה", "וכהן", "אסור", "לישא", "בתו", "ואסור", "נמי", "לבא", "זה", "בזה", "ותו", "הא", "מותר", "אסור", "והרי", "גר", "שנשא", "בת", "ישראל", "וכהן", "מותר", "לישא", "בתו", "ומותרין", "לבא", "זה", "בזה"]

def context74bp5 : List String := ["אלא", "אמר", "רב", "נתן", "בר", "הושעיא", "ה\"ק", "כל", "שכהן", "אסור", "לישא", "את", "בתו", "ומאי", "ניהו", "גר", "שנשא", "גיורת", "וכר'", "אליעזר", "בן", "יעקב", "מותרין", "לבא", "זה", "בזה"]
abbrev forward2148 (priestForbidden mayMarry : Bool) := !priestForbidden || mayMarry
abbrev converse2148 (priestForbidden mayMarry : Bool) := priestForbidden || !mayMarry
def inPassage (p : Person) : Bool :=
  if p = «rebbi-nathan-b-hoshaiah» then decide ((context74bp5.drop 2).take 4 = ["רב", "נתן", "בר", "הושעיא"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rebbi-nathan-b-hoshaiah» = true ∧
     (words.drop 0).take 13 = ["והרי", "חלל", "שנשא", "חללה", "וכהן", "אסור", "לישא", "בתו", "ואסור", "נמי", "לבא", "זה", "בזה"]) ∧
    (forward2148 f m = false ↔ f = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (f m : Bool) :
    (inPassage «rebbi-nathan-b-hoshaiah» = true ∧
     (words.drop 13).take 17 = ["ותו", "הא", "מותר", "אסור", "והרי", "גר", "שנשא", "בת", "ישראל", "וכהן", "מותר", "לישא", "בתו", "ומותרין", "לבא", "זה", "בזה"]) ∧
    (converse2148 f m = false ↔ f = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.TwoObjectionsToTheRuleOfThePriestsDaughter
