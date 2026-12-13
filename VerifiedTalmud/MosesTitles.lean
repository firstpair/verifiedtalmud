import VerifiedTalmud.Catalog
/-! Megillah 13a:3–7. SOURCE: the verse cited in Rabbi
Shimon ben Pazi's exposition and its six glosses. MODEL: use only the six
specified name positions, in order. Resolve the two spellings of Soco here.
Distinguish figurative fatherhood from literal parenthood. -/
namespace Talmud.MosesTitles
open Catalog

def citation : List String := ["ירד", "אבי", "גדור", "ואת", "חבר", "אבי", "שוכו", "ואת", "יקותיאל", "אבי", "זנוח"]
def commentary : List String := ["ירד", "זה", "משה", "ולמה", "נקרא", "שמו", "ירד", "שירד", "להם", "לישראל", "מן", "בימיו", "גדור", "שגדר", "פרצותיהן", "של", "ישראל", "חבר", "שחיבר", "את", "ישראל", "לאביהן", "שבשמים", "סוכו", "שנעשה", "להם", "לישראל", "כסוכה", "יקותיאל", "שקוו", "ישראל", "לאל", "בימיו", "זנוח", "שהזניח", "עונותיהן", "של", "ישראל"]
def gloss : List String := ["אבי", "אבי", "אבי", "אב", "בתורה", "אב", "בחכמה", "אב", "בנביאות"]

def labels (ws : List String) (indices : List Nat) :=
  indices.filterMap (fun n => ws[n]?)
def verseNames := labels citation [0,2,4,6,8,10]
def names := labels commentary [0,12,17,23,28,33]
def norm (w : String) := if w="שוכו" then "סוכו" else w
def interpret (a : Person) (w : String) :=
  if a=«rabbi-shimon-b-pazzi» ∧ norm w ∈ names then some «moses» else none

theorem alignment : verseNames ≠ names ∧ verseNames.map norm=names ∧ names.Nodup := by decide

theorem titles (w : String) (h : w ∈ verseNames) : interpret «rabbi-shimon-b-pazzi» w=some «moses» := by
  have ht : norm w ∈ names := alignment.2.1 ▸ List.mem_map_of_mem h
  simp [interpret,ht]

theorem fathers : citation.count "אבי"=3 ∧ gloss.count "אב"=3 ∧
    verseNames.length=2*citation.count "אבי" := by decide

theorem noLiteral {α : Type} (f : Person → α) (parent : α → α → Prop)
    (irr : ∀ x, ¬parent x x) (g : String → α)
    (assign : ∀ w, interpret «rabbi-shimon-b-pazzi» w=some «moses» → g w=f «moses») :
    ¬parent (g "ירד") (g "גדור") := by
  rw [assign _ (titles _ (by decide)), assign _ (titles _ (by decide))]
  exact irr _

end Talmud.MosesTitles
