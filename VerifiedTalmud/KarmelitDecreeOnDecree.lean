import VerifiedTalmud.Catalog
/-! 11b:2–3. The first flag marks the two Torah domains. A karmelit is itself rabbinic, so including it needs a decree upon a decree. Code the private domain 1, the public domain 2 and the karmelit 3. Abaye argues that the first two were already taught. -/
namespace Talmud.KarmelitDecreeOnDecree
open Catalog

def paragraph2 : List String := ["איבעיא", "להו", "כרמלית", "מאי", "אמר", "אביי", "היא", "היא", "רבא", "אמר", "היא", "גופה", "גזירה", "ואנן", "ניקום", "ונגזור", "גזירה", "לגזירה"]
def paragraph3 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דקתני", "וכן", "בגת", "מאי", "גת", "אי", "רשות", "היחיד", "תנינא", "אי", "רשות", "הרבים", "תנינא", "אלא", "לאו", "כרמלית"]

def words : List String := paragraph2 ++ paragraph3
abbrev decreed (torahDomains decreeOnDecree : Bool) := torahDomains || decreeOnDecree
abbrev pressDomain (isPrivate isPublic : Bool) : Nat := if isPrivate then 1 else if isPublic then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 8 = ["היא", "גופה", "גזירה", "ואנן", "ניקום", "ונגזור", "גזירה", "לגזירה"]) ∧
    (decreed false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 3 = ["אלא", "לאו", "כרמלית"]) ∧
    (pressDomain false false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KarmelitDecreeOnDecree
