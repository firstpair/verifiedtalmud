import VerifiedTalmud.Catalog
/-! 81b:17–18. Fields are ranked 0 fallow, 1 plowed, 2 sown, and the corpse is moved to the lower rank. Between plowed and sown, to the plowed; between fallow and plowed, to the fallow. The first flag marks a corpse lying on the boundary path, the second fields of the same kind. Rav Beivai says the baraita speaks of a corpse on the path: since it may be moved, he moves it wherever he wishes; a met mitzva lying in a field acquires its place. -/
namespace Talmud.CorpseMovedToTheFallowField
open Catalog

def paragraph17 : List String := ["שדה", "ניר", "ושדה", "זרע", "מפנהו", "לשדה", "ניר", "היו", "שתיהן", "בורות", "שתיהן", "נירות", "שתיהן", "זרועות", "מפנהו", "למקום", "שירצה"]
def paragraph18 : List String := ["אמר", "רב", "ביבי", "במוטל", "על", "המיצר", "מתוך", "שניתן", "לפנותו", "מפנהו", "לכל", "מקום", "שירצה"]

def words : List String := paragraph17 ++ paragraph18
abbrev moveTo (a b : Nat) : Nat := min a b
abbrev anyPlace (onBoundary sameKind : Bool) : Bool := onBoundary || sameKind

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 17).take 3 = ["אמר", "רב", "ביבי"]) else
  false

theorem textualCase  :
    (inPassage «rav-bivi» = true ∧
     (words.drop 0).take 7 = ["שדה", "ניר", "ושדה", "זרע", "מפנהו", "לשדה", "ניר"]) ∧
    (moveTo 1 2 = 1 ∧ moveTo 0 1 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-bivi» = true ∧
     (words.drop 23).take 7 = ["מתוך", "שניתן", "לפנותו", "מפנהו", "לכל", "מקום", "שירצה"]) ∧
    (anyPlace true s = true ∧ anyPlace false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CorpseMovedToTheFallowField
