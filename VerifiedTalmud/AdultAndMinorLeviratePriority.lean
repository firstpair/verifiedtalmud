import VerifiedTalmud.Catalog
/-! 111b:6. The prior adult union stands whether the same brother or another acts second. His proposal concerns the minor displaced when the adult union comes second. The identity of the second brother does not control this ordering. -/
namespace Talmud.AdultAndMinorLeviratePriority
open Catalog

def words : List String := ["גדולה", "וקטנה", "בא", "יבם", "על", "הגדולה", "וחזר", "ובא", "על", "הקטנה", "או", "שבא", "אחיו", "על", "הקטנה", "לא", "פסל", "את", "הגדולה", "בא", "יבם", "על", "הקטנה", "וחזר", "ובא", "על", "הגדולה", "או", "שבא", "אחיו", "על", "הגדולה", "פסל", "את", "הקטנה", "ר'", "אלעזר", "אומר", "מלמדין", "הקטנה", "שתמאן", "בו:"]

def firstDisplaced (minorFirst _sameBrother : Bool) := minorFirst
def refusalProposed (minorFirst : Bool) := minorFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 35).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase (same : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 2).take 8 = ["בא", "יבם", "על", "הגדולה", "וחזר", "ובא", "על", "הקטנה"] ∧
     (words.drop 10).take 9 = ["או", "שבא", "אחיו", "על", "הקטנה", "לא", "פסל", "את", "הגדולה"]) ∧
    (firstDisplaced false same = false) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem consequence (m same : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 19).take 8 = ["בא", "יבם", "על", "הקטנה", "וחזר", "ובא", "על", "הגדולה"] ∧
     (words.drop 32).take 3 = ["פסל", "את", "הקטנה"] ∧
     (words.drop 38).take 4 = ["מלמדין", "הקטנה", "שתמאן", "בו:"]) ∧
    (firstDisplaced m same = refusalProposed m ∧ firstDisplaced true same = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases same <;> decide

end Talmud.AdultAndMinorLeviratePriority
