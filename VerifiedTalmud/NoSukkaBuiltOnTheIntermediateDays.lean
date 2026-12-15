import VerifiedTalmud.Catalog
/-! 9a:7–8. Beit Hillel need the verse to teach that a sukka may be built on the intermediate festival days. The first flag marks following Rabbi Eliezer, the second the intermediate days. Beit Shammai hold like Rabbi Eliezer (ben Hyrcanus) that a sukka is not built on the intermediate days. -/
namespace Talmud.NoSukkaBuiltOnTheIntermediateDays
open Catalog

def paragraph7 : List String := ["ובית", "הלל", "ההוא", "מיבעי", "ליה", "לעושין", "סוכה", "בחולו", "של", "מועד"]
def paragraph8 : List String := ["ובית", "שמאי", "סבירא", "להו", "כרבי", "אליעזר", "דאמר", "אין", "עושין", "סוכה", "בחולו", "של", "מועד"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayBuild (followsEliezer intermediate : Bool) : Bool := !(followsEliezer && intermediate)
abbrev followsWhom (p : Person) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 2 = ["כרבי", "אליעזר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 10 = ["ובית", "הלל", "ההוא", "מיבעי", "ליה", "לעושין", "סוכה", "בחולו", "של", "מועד"]) ∧
    (mayBuild false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 7 = ["דאמר", "אין", "עושין", "סוכה", "בחולו", "של", "מועד"]) ∧
    (mayBuild (followsWhom «rabbi-eliezer-b-hyrcanus») true = false ∧ mayBuild e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NoSukkaBuiltOnTheIntermediateDays
