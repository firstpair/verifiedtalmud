import VerifiedTalmud.Catalog
/-! 85a:5–7. Code the absence and presence of compassion in the two episodes, and the onset and cessation of suffering as opposite outcomes. Among binary functions the two reports determine a unique contrast. This represents the narrative alone. The contrast with Rabbi Elazar is explicit. When both stages share a single description, no function from that description alone can distinguish them. -/
namespace Talmud.YehudaHaNasiAndTheTwoActsOfMercy
open Catalog

def paragraph5 : List String := ["ואפ\"ה", "יסורי", "דר'", "אלעזר", "בר'", "שמעון", "עדיפי", "מדרבי", "דאילו", "ר\"א", "בר\"ש", "מאהבה", "באו", "ומאהבה", "הלכו", "דרבי", "ע\"י", "מעשה", "באו", "וע\"י", "מעשה", "הלכו"]
def paragraph6 : List String := ["ע\"י", "מעשה", "באו", "מאי", "היא", "דההוא", "עגלא", "דהוו", "קא", "ממטו", "ליה", "לשחיטה", "אזל", "תליא", "לרישיה", "בכנפיה", "דרבי", "וקא", "בכי", "אמר", "ליה", "זיל", "לכך", "נוצרת", "אמרי", "הואיל", "ולא", "קא", "מרחם", "ליתו", "עליה", "יסורין"]
def paragraph7 : List String := ["וע\"י", "מעשה", "הלכו", "יומא", "חד", "הוה", "קא", "כנשא", "אמתיה", "דרבי", "ביתא", "הוה", "שדיא", "בני", "כרכושתא", "וקא", "כנשא", "להו", "אמר", "לה", "שבקינהו", "כתיב", "(תהלים", "קמה,", "ט)", "ורחמיו", "על", "כל", "מעשיו", "אמרי", "הואיל", "ומרחם", "נרחם", "עליה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def sequenceFits (f : Bool → Bool) := f false = true ∧ f true = false

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 15).take 1 = ["דרבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 3).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (f : Bool → Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 47).take 7 = ["הואיל", "ולא", "קא", "מרחם", "ליתו", "עליה", "יסורין"] ∧
     (words.drop 84).take 4 = ["הואיל", "ומרחם", "נרחם", "עליה"]) ∧
    (sequenceFits f ↔ f = Bool.not) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; funext x; cases x; exact h.1; exact h.2
  · rintro rfl; exact ⟨rfl,rfl⟩

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 11).take 4 = ["מאהבה", "באו", "ומאהבה", "הלכו"] ∧
     (words.drop 16).take 6 = ["ע\"י", "מעשה", "באו", "וע\"י", "מעשה", "הלכו"]) ∧
    (∀ d : Bool, ¬ ∃ f : Bool → Bool, f d = true ∧ f d = false) := by
  refine ⟨by decide, ?_⟩
  rintro d ⟨f,a,b⟩; have k := a.symm.trans b; contradiction

end Talmud.YehudaHaNasiAndTheTwoActsOfMercy
