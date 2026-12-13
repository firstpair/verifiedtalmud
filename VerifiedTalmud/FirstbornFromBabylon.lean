import VerifiedTalmud.Catalog
/-! 21a:12. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.FirstbornFromBabylon
open Catalog

def words : List String := ["ואם", "באו", "תמימין", "כו'", "ורמינהו", "בן", "אנטיגנוס", "העלה", "בכורות", "מבבל", "ולא", "קבלו", "ממנו", "אמר", "רב", "חסדא", "לא", "קשיא", "הא", "ר'", "ישמעאל", "הא", "ר'", "עקיבא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-chisda» then atWords ["רב", "חסדא"] else
  if p = «rabbi-yishmael-b-elisha» then atWords ["ר'", "ישמעאל"] else
  if p = «rabbi-akiva» then atWords ["ר'", "עקיבא"] else
  []

theorem challenge :
    witness «rav-chisda» = [14] ∧
    atWords ["באו", "תמימין"] = [1] ∧
    atWords ["העלה", "בכורות", "מבבל"] = [7] ∧
    atWords ["ולא", "קבלו", "ממנו"] = [10] := by decide

theorem alternatives :
    witness «rav-chisda» = [14] ∧
    witness «rabbi-yishmael-b-elisha» = [19] ∧
    witness «rabbi-akiva» = [22] ∧
    atWords ["לא", "קשיא"] = [16] ∧
    atWords ["הא"] = [18, 21] := by decide

end Talmud.FirstbornFromBabylon
