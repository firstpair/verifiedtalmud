import VerifiedTalmud.Catalog
/-! 103a:12–14. The first flag marks carrying a living animal, the second that Rabbi Natan’s view is followed; the mishna follows not Rabbi Natan, so carrying it is prohibited by Torah law. The first flag marks Rabbi Akiva’s view that boundaries are Torah law, the second that the lamb came from outside the boundary; the mishna follows him. ר"ע is Rabbi Akiva; Rabbi Eliezer is the Tanna of the mishna disputing the Rabbis. -/
namespace Talmud.PaschalLambOnTheShoulder
open Catalog

def paragraph12 : List String := ["ואידך", "הא", "דקתני", "התם", "משום", "דקא", "בעי", "איפלוגי", "ר'", "אליעזר", "ורבנן"]
def paragraph13 : List String := ["ואידך", "דומיא", "דהרכיבו", "והבאתו", "מחוץ", "לתחום", "קתני", "דרבנן"]
def paragraph14 : List String := ["ואידך", "הרכיבו", "דלא", "כרבי", "נתן", "דאמר", "החי", "נושא", "את", "עצמו", "הבאתו", "מחוץ", "לתחום", "כר\"ע", "דאמר", "תחומין", "דאורייתא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev torahCarrying (animalCarried followsNatan : Bool) := animalCarried && !followsNatan
abbrev boundaryTorahLaw (followsAkiva outsideBoundary : Bool) := followsAkiva && outsideBoundary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 3 = ["איפלוגי", "ר'", "אליעזר"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 21).take 3 = ["דלא", "כרבי", "נתן"]) else
  if p = «rabbi-akiva» then decide ((words.drop 32).take 2 = ["כר\"ע", "דאמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 8 = ["דלא", "כרבי", "נתן", "דאמר", "החי", "נושא", "את", "עצמו"]) ∧
    (torahCarrying true n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 3 = ["הבאתו", "מחוץ", "לתחום"]) ∧
    (boundaryTorahLaw true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PaschalLambOnTheShoulder
