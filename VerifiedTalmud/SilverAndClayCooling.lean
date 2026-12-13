import VerifiedTalmud.Catalog
/-! 78a:8. Rav Pappa’s first rule in the discussion of Rava’s practice allows a partly filled silver cup alone among the four cases. The second report also forbids the partly filled silver cup. Both reports reject both states of the earthenware cup and the full silver one. -/
namespace Talmud.SilverAndClayCooling
open Catalog

def words : List String := ["רבה", "מצטנן", "בינוקא", "רבא", "מצטנן", "בכסא", "דכספא", "אמר", "רב", "פפא", "כסא", "דכספא", "מלא", "אסור", "חסר", "שרי", "דפחרא", "אידי", "ואידי", "אסור", "משום", "דמישחל", "שחיל", "רב", "(פפא)", "אמר", "כסא", "דכספא", "חסר", "נמי", "אסור", "משום", "דמזדריב"]

def firstView (silver full : Bool) := silver && !full
def secondView (_silver _full : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 8).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 17 = ["רבא", "מצטנן", "בכסא", "דכספא", "אמר", "רב", "פפא", "כסא", "דכספא", "מלא", "אסור", "חסר", "שרי", "דפחרא", "אידי", "ואידי", "אסור"]) ∧
    (firstView s f = true ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 7 = ["דפחרא", "אידי", "ואידי", "אסור", "משום", "דמישחל", "שחיל"] ∧
     (words.drop 26).take 7 = ["כסא", "דכספא", "חסר", "נמי", "אסור", "משום", "דמזדריב"]) ∧
    (firstView s f = secondView s f ↔ s = false ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.SilverAndClayCooling
