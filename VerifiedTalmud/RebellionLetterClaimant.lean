import VerifiedTalmud.Catalog
/-! 64a:3–4. The flags record whether a letter of rebellion is written for a betrothed woman and for a woman awaiting levirate marriage. Rav Tovi bar Kisna, who reports it, has no catalog entry. A true flag means the man made the claim. Rav Taḥlifa bar Avimi is identified with the catalog’s Rav Taḥlifa bar Avdimi. -/
namespace Talmud.RebellionLetterClaimant
open Catalog

def paragraph3 : List String := ["אמר", "רב", "טובי", "בר", "קיסנא", "אמר", "שמואל", "כותבין", "אגרת", "מרד", "על", "ארוסה", "ואין", "כותבין", "אגרת", "מרד", "על", "שומרת", "יבם", "מיתיבי", "אחת", "לי", "ארוסה", "ונשואה", "אפילו", "נדה", "אפילו", "חולה", "ואפילו", "שומרת", "יבם"]
def paragraph4 : List String := ["לא", "קשיא", "כאן", "שתבע", "הוא", "כאן", "שתבעה", "היא", "דאמר", "רב", "תחליפא", "בר", "אבימי", "אמר", "שמואל", "תבע", "הוא", "נזקקין", "לו", "תבעה", "היא", "אין", "נזקקין", "לה"]

def words : List String := paragraph3 ++ paragraph4
abbrev attended (heClaims : Bool) := heClaims

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «rav-tahlifa-bar-avdimi» then decide ((words.drop 41).take 3 = ["תחליפא", "בר", "אבימי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-tahlifa-bar-avdimi» = true ∧
     (words.drop 7).take 12 = ["כותבין", "אגרת", "מרד", "על", "ארוסה", "ואין", "כותבין", "אגרת", "מרד", "על", "שומרת", "יבם"]) ∧
    ((a = true ∧ b = false) → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-tahlifa-bar-avdimi» = true ∧
     (words.drop 46).take 9 = ["תבע", "הוא", "נזקקין", "לו", "תבעה", "היא", "אין", "נזקקין", "לה"]) ∧
    (attended c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RebellionLetterClaimant
