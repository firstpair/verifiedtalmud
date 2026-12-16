import VerifiedTalmud.Catalog
/-! 19a:12–15. Rabbi Elazar’s statement is read as allowing a first designation when none was made before. The baraita permits the change while one foot remains in the water. -/
namespace Talmud.OneFootStillInTheWater
open Catalog

def paragraph12 : List String := ["אר\"א", "טבל", "ועלה", "מחזיק", "עצמו", "לכל", "מה", "שירצה"]
def paragraph13 : List String := ["מיתיבי", "עודהו", "רגלו", "אחת", "במים", "הוחזק", "לדבר", "קל", "מחזיק", "עצמו", "לדבר", "חמור", "עלה", "שוב", "אינו", "מחזיק"]
def paragraph14 : List String := ["מאי", "לאו", "אינו", "מחזיק", "כלל"]
def paragraph15 : List String := ["לא", "עודהו", "אע\"פ", "שהוחזק", "מחזיק", "עלה", "אם", "לא", "הוחזק", "מחזיק", "ואם", "הוחזק", "אינו", "מחזיק"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev designate248 (foot prior : Bool) := foot || !prior

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 1 = ["אר\"א"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 1).take 7 = ["טבל", "ועלה", "מחזיק", "עצמו", "לכל", "מה", "שירצה"] ∧
     (words.drop 34).take 9 = ["עלה", "אם", "לא", "הוחזק", "מחזיק", "ואם", "הוחזק", "אינו", "מחזיק"]) ∧
    (designate248 false p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 11 = ["עודהו", "רגלו", "אחת", "במים", "הוחזק", "לדבר", "קל", "מחזיק", "עצמו", "לדבר", "חמור"]) ∧
    (designate248 f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OneFootStillInTheWater
