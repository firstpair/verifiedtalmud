import VerifiedTalmud.Catalog
/-! 39a:15. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.FreedomAfterConversion
open Catalog

def words : List String := ["איתיביה", "ר'", "אבא", "לעולא", "גר", "שמת", "ובזבזו", "ישראל", "נכסיו", "והיו", "בהן", "עבדים", "בין", "גדולים", "ובין", "קטנים", "קנו", "עצמן", "בני", "חורין", "אבא", "שאול", "אומר", "גדולים", "קנו", "עצמן", "בני", "חורין", "קטנים", "כל", "המחזיק", "בהן", "זכה", "בהן"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-abba» then atWords ["ר'", "אבא"] else
  if p = «ulla» then atWords ["לעולא"] else
  if p = «abba-shaul» then atWords ["אבא", "שאול"] else
  []

theorem objection :
    witness «rabbi-abba» = [1] ∧
    witness «ulla» = [3] ∧
    atWords ["גר", "שמת"] = [4] ∧
    atWords ["בין", "גדולים", "ובין", "קטנים"] = [12] ∧
    atWords ["קנו", "עצמן", "בני", "חורין"] = [16, 24] := by decide

theorem qualification :
    witness «abba-shaul» = [20] ∧
    atWords ["גדולים", "קנו", "עצמן", "בני", "חורין"] = [23] ∧
    atWords ["קטנים", "כל", "המחזיק", "בהן", "זכה", "בהן"] = [28] := by decide

end Talmud.FreedomAfterConversion
