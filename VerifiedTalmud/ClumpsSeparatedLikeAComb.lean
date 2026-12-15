import VerifiedTalmud.Catalog
/-! 24a:7–8. When one can take a handful from each by itself they are fit; mixed and inseparable they are unfit. The first flag marks clumps, the second that they are separated like the teeth of a comb. Rava says the mishna may speak of such separated clumps, which do touch. -/
namespace Talmud.ClumpsSeparatedLikeAComb
open Catalog

def paragraph7 : List String := ["כי", "יכול", "לקמוץ", "מיהא", "כשירות", "אמאי", "הך", "דמערב", "הא", "לא", "נגע"]
def paragraph8 : List String := ["אמר", "רבא", "דלמא", "בגושין", "המחולקין", "העשויין", "כמסרק"]

def words : List String := paragraph7 ++ paragraph8
abbrev mixFit (mixed canSeparate : Bool) : Bool := !mixed || canSeparate
abbrev comb (clumps separated : Bool) : Bool := clumps && separated

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["כי", "יכול", "לקמוץ", "מיהא", "כשירות"]) ∧
    (mixFit true true = true ∧ mixFit true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 7 = ["אמר", "רבא", "דלמא", "בגושין", "המחולקין", "העשויין", "כמסרק"]) ∧
    (comb c s = true ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.ClumpsSeparatedLikeAComb
