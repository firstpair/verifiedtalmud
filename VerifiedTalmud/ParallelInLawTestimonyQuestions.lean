import VerifiedTalmud.Catalog
/-! 28a:29–31. Remove the distinction between the wife’s mother and father when comparing the relative positions in the two lists. From the prospective witness the wife’s father is respectively his brother, paternal uncle or maternal uncle. In each case the other party is that relative’s son-in-law. -/
namespace Talmud.ParallelInLawTestimonyQuestions
open Catalog

def paragraph29 : List String := ["אמר", "רב", "נחמן", "אחי", "חמותי", "לא", "יעיד", "לי", "בן", "אחי", "חמותי", "לא", "יעיד", "לי", "בן", "אחות", "חמותי", "לא", "יעיד", "לי", "ותנא", "תונא", "בעל", "אחותו", "ובעל", "אחות", "אביו", "ובעל", "אחות", "אמו", "הן", "ובניהן", "וחתניהן"]
def paragraph30 : List String := ["אמר", "רב", "אשי", "כי", "הוינן", "בי", "עולא", "איבעי", "לן", "אחי", "חמיו", "מהו", "בן", "אחי", "חמיו", "מהו", "בן", "אחות", "חמיו", "מהו"]
def paragraph31 : List String := ["אמר", "לן", "תניתוה", "אחיו", "ואחי", "אביו", "ואחי", "אמו", "הן", "ובניהן", "וחתניהן"]

def words : List String := paragraph29 ++ paragraph30 ++ paragraph31
inductive Role where | brother | paternalUncle | maternalUncle deriving DecidableEq
abbrev relationship (p : List String) (start width : Nat) := (p.drop start).take width
abbrev maternal := [relationship paragraph29 3 1, relationship paragraph29 8 2, relationship paragraph29 14 2]
abbrev paternal := [relationship paragraph30 9 1, relationship paragraph30 12 2, relationship paragraph30 16 2]
def reverseRole : List String → Option Role
  | ["אחי"] => some .brother
  | ["בן","אחי"] => some .paternalUncle
  | ["בן","אחות"] => some .maternalUncle
  | _ => none

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «ulla» then decide ((words.drop 38).take 2 = ["בי", "עולא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 3).take 17 = ["אחי", "חמותי", "לא", "יעיד", "לי", "בן", "אחי", "חמותי", "לא", "יעיד", "לי", "בן", "אחות", "חמותי", "לא", "יעיד", "לי"] ∧
     (words.drop 42).take 11 = ["אחי", "חמיו", "מהו", "בן", "אחי", "חמיו", "מהו", "בן", "אחות", "חמיו", "מהו"]) ∧
    (maternal = paternal ∧ paternal.Nodup ∧ paternal.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 53).take 11 = ["אמר", "לן", "תניתוה", "אחיו", "ואחי", "אביו", "ואחי", "אמו", "הן", "ובניהן", "וחתניהן"]) ∧
    (paternal.map reverseRole = [some .brother, some .paternalUncle, some .maternalUncle]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParallelInLawTestimonyQuestions
