import VerifiedTalmud.Catalog
/-! 105a:2. Use the numbers in the version taught by Rabba bar Rav Huna. This is the arithmetic behind the first side of the dilemma. The dilemma itself is left unresolved. -/
namespace Talmud.FiveHandlersThreeLeft
open Catalog

def words : List String := ["רבה", "בר", "רב", "הונא", "מתני", "לה", "בגברי", "במתעסקין", "בו", "חמשה", "בני", "אדם", "ונפקו", "תלתא", "ופשו", "להו", "תרי", "מאי", "בתר", "רוב", "מתעסקין", "אזלינן", "או", "בתר", "בהמה", "אזלינן", "תיקו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (n o : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 9).take 8 = ["חמשה", "בני", "אדם", "ונפקו", "תלתא", "ופשו", "להו", "תרי"]) ∧
    (n = 5 → o = 3 → n - o = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n o : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 18).take 4 = ["בתר", "רוב", "מתעסקין", "אזלינן"]) ∧
    (n = 5 → o = 3 → n < 2*o) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveHandlersThreeLeft
