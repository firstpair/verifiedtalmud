import VerifiedTalmud.Catalog
/-! 21b:1–2. “For you” and not for dogs; the first flag selects Rabbi Akiva’s view, who appears only abbreviated and is not named here, the second cooking for a dog. One is responsible for feeding one’s dogs but not gentiles. -/
namespace Talmud.ForYouNotForDogsOrGentiles
open Catalog

def paragraph1 : List String := ["לכם", "ולא", "לכלבים", "דברי", "רבי", "יוסי", "הגלילי", "ר\"ע", "אומר", "אפילו", "נפש", "בהמה", "במשמע", "אם", "כן", "מה", "תלמוד", "לומר", "לכם", "לכם", "ולא", "לעובדי", "כוכבים"]
def paragraph2 : List String := ["ומה", "ראית", "לרבות", "את", "הכלבים", "ולהוציא", "את", "העובדי", "כוכבים", "מרבה", "אני", "את", "הכלבים", "שמזונותן", "עליך", "ומוציא", "אני", "את", "העובדי", "כוכבים", "שאין", "מזונותן", "עליך:"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayCookFor (akivaView forDog : Bool) := akivaView && forDog
abbrev includedByAkiva (sustenanceOnYou isGentile : Bool) := sustenanceOnYou && !isGentile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 5).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 3 = ["לכם", "ולא", "לכלבים"]) ∧
    (mayCookFor false true = false ∧ mayCookFor true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 32).take 6 = ["מרבה", "אני", "את", "הכלבים", "שמזונותן", "עליך"]) ∧
    (includedByAkiva true false = true ∧ includedByAkiva false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForYouNotForDogsOrGentiles
