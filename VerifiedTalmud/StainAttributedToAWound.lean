import VerifiedTalmud.Catalog
/-! 58b:5–6. The flags mark a wound and its ability to reopen and bleed. The sage who ruled is named by an abbreviation and is not linked. -/
namespace Talmud.StainAttributedToAWound
open Catalog

def paragraph5 : List String := ["עד", "כמה", "תולה", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "עד", "כגריס", "של", "פול", "ואף", "ע\"פ", "שלא", "הרגה", "ותולה", "בבנה", "או", "בבעלה", "אם", "יש", "בה", "מכה", "והיא", "יכולה", "להגלע", "ולהוציא", "דם", "הרי", "זו", "תולה"]
def paragraph6 : List String := ["מעשה", "באשה", "אחת", "שבאת", "לפני", "ר\"ע", "אמרה", "לו", "ראיתי", "כתם", "אמר", "לה", "שמא", "מכה", "היתה", "ביך", "אמרה", "לו", "הן", "וחיתה", "אמר", "לה", "שמא", "יכולה", "להגלע", "ולהוציא", "דם", "אמרה", "לו", "הן", "וטהרה", "ר\"ע"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayAttribute (hasWound canReopen : Bool) := hasWound && canReopen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 4).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 20).take 12 = ["אם", "יש", "בה", "מכה", "והיא", "יכולה", "להגלע", "ולהוציא", "דם", "הרי", "זו", "תולה"]) ∧
    (mayAttribute true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w c : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 54).take 8 = ["שמא", "יכולה", "להגלע", "ולהוציא", "דם", "אמרה", "לו", "הן"]) ∧
    (mayAttribute w c = true ↔ (w = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.StainAttributedToAWound
