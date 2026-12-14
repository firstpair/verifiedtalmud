import VerifiedTalmud.Catalog
/-! 101b:19. The first flag marks a priest and the second a relative of the leper. Moses was not a priest. Only a priest who is not her relative may quarantine; Aaron, her brother, would be excluded as a relative, which is the difficulty for Rav. -/
namespace Talmud.WhoQuarantinedMiriam
open Catalog

def words : List String := ["מיתיבי", "מרים", "מי", "הסגירה", "א\"ת", "משה", "הסגירה", "משה", "זר", "הוא"]

abbrev mayQuarantine (priest relative : Bool) := priest && !relative

def inPassage (p : Person) : Bool :=
  if p = «miriam» then decide ((words.drop 1).take 2 = ["מרים", "מי"]) else
  if p = «moses» then decide ((words.drop 5).take 2 = ["משה", "הסגירה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «miriam» = true ∧
     inPassage «moses» = true ∧
     (words.drop 7).take 3 = ["משה", "זר", "הוא"]) ∧
    (mayQuarantine false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «miriam» = true ∧
     inPassage «moses» = true ∧
     (words.drop 1).take 3 = ["מרים", "מי", "הסגירה"]) ∧
    (mayQuarantine true true = false ∧ mayQuarantine p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhoQuarantinedMiriam
