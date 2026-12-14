import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51a:6–7. The first flag marks the stepdaughter, the second a creditor’s standing. The husbands’ own daughters collect only from unsold property. She collects even from liened property because she is like a creditor. -/
namespace Talmud.StepdaughterLikeACreditor
open Catalog

def paragraph6 : List String := ["מתיב", "רב", "הונא", "בר", "מנוח", "מתו", "בנותיהן", "נזונות", "מנכסים", "בני", "חורין"]
def paragraph7 : List String := ["והיא", "נזונת", "מנכסים", "משועבדים", "מפני", "שהיא", "כבעלת", "חוב"]

def words : List String := paragraph6 ++ paragraph7
abbrev collectsFromLiened (stepdaughter creditorStanding : Bool) := stepdaughter && creditorStanding

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-manoah» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "מנוח"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-huna-b-manoah» = true ∧
     (words.drop 5).take 6 = ["מתו", "בנותיהן", "נזונות", "מנכסים", "בני", "חורין"]) ∧
    (collectsFromLiened false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-huna-b-manoah» = true ∧
     (words.drop 11).take 8 = ["והיא", "נזונת", "מנכסים", "משועבדים", "מפני", "שהיא", "כבעלת", "חוב"]) ∧
    (collectsFromLiened true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StepdaughterLikeACreditor
