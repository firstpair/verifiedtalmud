import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111b:15. Model disjoint sources for the twenty-three cities. The proposed reading at the top of the next page requires excluding other ways to acquire the cities absent from Seguv’s holdings. Leave an alternative source open. For any paternal share below twenty-three construct two allocations with differing shares from the wife. This tests the informational limit of the count. -/
namespace Talmud.YairsCitiesInGilead
open Catalog

def words : List String := ["ואומר", "(דברי", "הימים", "א", "ב,", "כב)", "ושגוב", "הוליד", "את", "יאיר", "ויהי", "לו", "עשרים", "ושלש", "ערים", "בארץ", "הגלעד"]
def context112ap1 : List String := ["וכי", "מנין", "ליאיר", "שלא", "היה", "לו", "לשגוב", "מלמד", "שנשא", "יאיר", "אשה", "ומתה", "וירשה"]


def cities (paternal wife other : Nat) := paternal + wife + other

def inPassage (p : Person) : Bool :=
  if p = «seguv» then decide ((words.drop 6).take 1 = ["ושגוב"]) else
  if p = «yair-son-of-seguv» then decide ((words.drop 8).take 2 = ["את", "יאיר"]) else
  false

theorem excludingOtherSources (p w o : Nat) :
    (inPassage «yair-son-of-seguv» = true ∧
     inPassage «seguv» = true ∧
     (context112ap1.drop 0).take 7 = ["וכי", "מנין", "ליאיר", "שלא", "היה", "לו", "לשגוב"] ∧
     (context112ap1.drop 7).take 6 = ["מלמד", "שנשא", "יאיר", "אשה", "ומתה", "וירשה"] ∧
     (words.drop 6).take 11 = ["ושגוב", "הוליד", "את", "יאיר", "ויהי", "לו", "עשרים", "ושלש", "ערים", "בארץ", "הגלעד"]) ∧
    (cities p w o = 23 → (w = 23 - p ↔ o = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold cities
  omega

theorem countAlone (p : Nat) :
    (inPassage «yair-son-of-seguv» = true ∧
     inPassage «seguv» = true ∧
     (context112ap1.drop 0).take 7 = ["וכי", "מנין", "ליאיר", "שלא", "היה", "לו", "לשגוב"] ∧
     (words.drop 10).take 7 = ["ויהי", "לו", "עשרים", "ושלש", "ערים", "בארץ", "הגלעד"]) ∧
    (p < 23 → cities p (23-p) 0 = 23 ∧ cities p 0 (23-p) = 23 ∧ 23-p ≠ 0) := by
  refine ⟨by decide, ?_⟩
  unfold cities
  omega

end Talmud.YairsCitiesInGilead
