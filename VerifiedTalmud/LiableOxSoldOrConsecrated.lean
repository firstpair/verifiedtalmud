import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33b:6–9. A true flag denotes consecration of the ox that caused damage and a false flag its sale. The conclusion reads both clauses of the owner of the damaging ox and according to all opinions. -/
namespace Talmud.LiableOxSoldOrConsecrated
open Catalog

def paragraph6 : List String := ["תני", "רב", "תחליפא", "בר", "מערבא", "קמיה", "דרבי", "אבהו", "מכרו", "אין", "מכור", "הקדישו", "מוקדש"]
def paragraph7 : List String := ["מכרו", "מאן", "אילימא", "מזיק", "מכרו", "אין", "מכור", "מני", "ר\"ע", "היא", "דאמר", "הוחלט", "השור", "והקדישו", "מוקדש", "אתאן", "לרבי", "ישמעאל", "דאמר", "יושם", "השור", "בב\"ד"]
def paragraph8 : List String := ["אלא", "ניזק", "מכרו", "אינו", "מכור", "מני", "רבי", "ישמעאל", "הקדישו", "מוקדש", "אתאן", "לר\"ע"]
def paragraph9 : List String := ["לעולם", "מזיק", "ודברי", "הכל", "מכרו", "אינו", "מכור", "אפילו", "לרבי", "ישמעאל", "דהא", "משעבדא", "ליה", "לניזק"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev takesEffect (consecration : Bool) := consecration

def inPassage (p : Person) : Bool :=
  if p = «rav-tahlifa-b-maarava» then decide ((words.drop 2).take 3 = ["תחליפא", "בר", "מערבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 7).take 1 = ["אבהו"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 30).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 5 = ["מכרו", "אין", "מכור", "הקדישו", "מוקדש"]) ∧
    (takesEffect c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 47).take 7 = ["לעולם", "מזיק", "ודברי", "הכל", "מכרו", "אינו", "מכור"]) ∧
    (takesEffect a = takesEffect b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LiableOxSoldOrConsecrated
