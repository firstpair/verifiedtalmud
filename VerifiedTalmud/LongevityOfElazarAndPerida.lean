import VerifiedTalmud.Catalog
/-! 27b:23–24. He never took a shortcut through a synagogue, never strode over the heads of the holy people, and never lifted his hands (for the priestly blessing) without a blessing: three. The abbreviation ר"א is settled by בן שמוע. The flags mark that nobody came to the study hall before him and that this held all his days. Both together make his merit. -/
namespace Talmud.LongevityOfElazarAndPerida
open Catalog

def paragraph23 : List String := ["שאלו", "תלמידיו", "את", "ר\"א", "בן", "שמוע", "במה", "הארכת", "ימים", "אמר", "להם", "מימי", "לא", "עשיתי", "קפנדריא", "לב\"ה", "ולא", "פסעתי", "על", "ראשי", "עם", "קדוש", "ולא", "נשאתי", "כפי", "בלא", "ברכה"]
def paragraph24 : List String := ["שאלו", "תלמידיו", "את", "ר'", "פרידא", "במה", "הארכת", "ימים", "אמר", "להם", "מימי", "לא", "קדמני", "אדם", "לבית", "המדרש"]

def words : List String := paragraph23 ++ paragraph24
abbrev practices (shortcut stride hands : Nat) : Nat := shortcut + stride + hands
abbrev firstAlways (noneBefore everyDay : Bool) : Bool := noneBefore && everyDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 4).take 3 = ["בן", "שמוע", "במה"]) else
  if p = «rabbi-perida» then decide ((words.drop 31).take 2 = ["פרידא", "במה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-perida» = true ∧
     (words.drop 11).take 4 = ["מימי", "לא", "עשיתי", "קפנדריא"]) ∧
    (a = 1 → b = 1 → c = 1 → practices a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold practices
  omega

theorem consequence (n e : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-perida» = true ∧
     (words.drop 37).take 6 = ["מימי", "לא", "קדמני", "אדם", "לבית", "המדרש"]) ∧
    (firstAlways n e = true ↔ n = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> decide

end Talmud.LongevityOfElazarAndPerida
