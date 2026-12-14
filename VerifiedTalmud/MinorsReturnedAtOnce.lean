import VerifiedTalmud.Catalog
/-! 35a:1–2. The first flag marks a minor; the second marks a case where the Sages’ decree applies. Rav Giddel, in Rav’s name, calls it a provisional ruling; the Gemara explains that an exchange of brides is rare, so no decree was made. -/
namespace Talmud.MinorsReturnedAtOnce
open Catalog

def paragraph1 : List String := ["וגזרו", "רבנן", "קטנה", "משום", "גדולה"]
def paragraph2 : List String := ["ומי", "גזרינן", "קטנה", "משום", "גדולה", "והתנן", "אם", "היו", "קטנות", "שאינן", "ראויות", "לילד", "מחזירין", "אותן", "מיד", "אמר", "רב", "גידל", "אמר", "רב", "הוראת", "שעה", "היתה", "מכלל", "דהואי", "אלא", "כהוראת", "שעה", "היתה", "וחילוף", "לא", "שכיח"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustWait (minor decreeApplies : Bool) : Bool := !minor || decreeApplies

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 22).take 1 = ["גידל"]) else
  if p = «rav» then decide ((words.drop 20).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["וגזרו", "רבנן", "קטנה", "משום", "גדולה"]) ∧
    (mustWait true true = true ∧ mustWait false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 9 = ["אם", "היו", "קטנות", "שאינן", "ראויות", "לילד", "מחזירין", "אותן", "מיד"] ∧
     (words.drop 34).take 3 = ["וחילוף", "לא", "שכיח"]) ∧
    (mustWait true false = false ∧ mustWait true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorsReturnedAtOnce
