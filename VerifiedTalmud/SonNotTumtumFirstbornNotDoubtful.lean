import VerifiedTalmud.Catalog
/-! 127a:8–9. The first flag marks a tumtum, the second a doubtful firstborn. “A son” excludes a tumtum, who takes no double share. A doubtful firstborn takes no double share either; only a certain son who is surely firstborn does. -/
namespace Talmud.SonNotTumtumFirstbornNotDoubtful
open Catalog

def paragraph8 : List String := ["אמר", "רבא", "תניא", "כוותיה", "דר'", "אמי", "בן", "ולא", "טומטום", "בכור", "ולא", "ספק"]
def paragraph9 : List String := ["בשלמא", "בן", "ולא", "טומטום", "כדר'", "אמי", "אלא", "בכור", "ולא", "ספק", "לאפוקי", "מאי"]

def words : List String := paragraph8 ++ paragraph9
abbrev doubleShare (tumtum doubtful : Bool) : Bool := !tumtum && !doubtful

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 4).take 2 = ["דר'", "אמי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 6).take 3 = ["בן", "ולא", "טומטום"]) ∧
    (doubleShare true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 18).take 6 = ["אלא", "בכור", "ולא", "ספק", "לאפוקי", "מאי"]) ∧
    (doubleShare false true = false ∧ doubleShare false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonNotTumtumFirstbornNotDoubtful
