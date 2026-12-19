import VerifiedTalmud.Catalog
/-! 51a:8–9. On the narrow reading, relations between these two unmarried people fall outside the term in the verse. On Rabbi Elazar’s broader reading, the absence of marital intent brings this case within the term. This explains the question alone. -/
namespace Talmud.ElazarScopeOfLiznot
open Catalog

def paragraph8 : List String := ["יכול", "אפילו", "פנויה", "הא", "לזנות", "כתיב"]
def paragraph9 : List String := ["כדר\"א", "דאמר", "פנוי", "הבא", "על", "הפנויה", "שלא", "לשום", "אישות", "עשאה", "זונה"]

def words : List String := paragraph8 ++ paragraph9
def includedInTerm (broadReading marriageIntent : Bool) : Bool := broadReading && !marriageIntent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 6).take 1 = ["כדר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 6 = ["יכול", "אפילו", "פנויה", "הא", "לזנות", "כתיב"]) ∧
    (includedInTerm false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (broadReading marriageIntent : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 8).take 9 = ["פנוי", "הבא", "על", "הפנויה", "שלא", "לשום", "אישות", "עשאה", "זונה"]) ∧
    (includedInTerm broadReading marriageIntent = true ↔ broadReading = true ∧ marriageIntent = false) := by
  refine ⟨by decide, ?_⟩
  cases broadReading <;> cases marriageIntent <;> decide

end Talmud.ElazarScopeOfLiznot
