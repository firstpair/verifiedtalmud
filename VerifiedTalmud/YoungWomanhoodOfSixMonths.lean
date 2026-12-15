import VerifiedTalmud.Catalog
/-! 65a:1–2. First flag: the wound has healed; second: Beit Hillel’s view. Until the wound heals, the blood is attributed to the hymen. Shmuel says only six months separate young womanhood from full adulthood, so twelve months are not available. -/
namespace Talmud.YoungWomanhoodOfSixMonths
open Catalog

def paragraph1 : List String := ["עד", "שתחיה", "המכה", "תנן"]
def paragraph2 : List String := ["אלא", "דיהיב", "לה", "כולהו", "בימי", "נערות", "נערות", "י\"ב", "חדש", "מי", "איכא", "והא", "אמר", "שמואל", "אין", "בין", "נערות", "לבגרות", "אלא", "ו'", "חדשים", "בלבד", "וכי", "תימא", "בציר", "מהכי", "הוא", "דליכא", "הא", "טפי", "איכא", "הא", "בלבד", "קאמר"]

def words : List String := paragraph1 ++ paragraph2
abbrev attributedToWound (healed hillelView : Bool) : Bool := hillelView && !healed
abbrev naarutMonths : Nat := 6

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["עד", "שתחיה", "המכה", "תנן"]) ∧
    (attributedToWound false true = true ∧ attributedToWound true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 8 = ["אין", "בין", "נערות", "לבגרות", "אלא", "ו'", "חדשים", "בלבד"]) ∧
    (naarutMonths = 6 ∧ naarutMonths < 12 ∧ 2 * naarutMonths = 12) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoungWomanhoodOfSixMonths
