import VerifiedTalmud.Catalog
/-! 3a:5–7. In the passage addressed to Aaron and his sons the initial exemption concerns impurity for the offerings under discussion. The shared language of profanation extends it to leftovers. The shared word for iniquity carries the exemption from leftovers to piggul. Following this path from impurity requires both links. -/
namespace Talmud.TwoVerbalLinksFromImpurity
open Catalog

def paragraph5 : List String := ["ואין", "חייבין", "עליהם", "משום", "פיגול", "נותר", "וטמא", "דכתיב", "בה", "בטומאה", "(ויקרא", "כב,", "ב)", "דבר", "אל", "אהרן", "ואל", "בניו", "וינזרו", "מקדשי", "בני", "ישראל", "ולא", "יחללו", "את", "שם", "[וגו']"]
def paragraph6 : List String := ["ויליף", "נותר", "חילול", "חילול", "מטומאה", "דכתיב", "גבי", "טומאה", "(ויקרא", "כב,", "ב)", "בני", "ישראל", "ולא", "יחללו", "וגו'", "וכתיב", "גבי", "נותר", "(ויקרא", "יט,", "ח)", "ואוכליו", "עונו", "ישא", "כי", "את", "קדש", "ה'", "חלל"]
def paragraph7 : List String := ["ויליף", "פיגול", "עון", "עון", "מנותר", "דכתיב", "גבי", "פיגול", "(ויקרא", "ז,", "יח)", "והנפש", "האוכלת", "ממנו", "עונה", "תשא", "וכתיב", "גבי", "נותר", "(ויקרא", "יט,", "ח)", "ואוכליו", "עונו", "ישא", "כי", "את", "קדש", "ה'", "חלל", "וכולהו", "בני", "ישראל", "ולא", "עובדי", "כוכבים"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev exempt (base profane guilt : Bool) := (base,base && profane,base && profane && guilt)

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 15).take 1 = ["אהרן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 13).take 5 = ["דבר", "אל", "אהרן", "ואל", "בניו"] ∧
     (words.drop 27).take 5 = ["ויליף", "נותר", "חילול", "חילול", "מטומאה"]) ∧
    ((exempt true true g).2.1 = true ∧ (exempt true false g).2.1 = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (p g : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 57).take 5 = ["ויליף", "פיגול", "עון", "עון", "מנותר"]) ∧
    ((exempt true p g).2.2 = true ↔ p = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

end Talmud.TwoVerbalLinksFromImpurity
