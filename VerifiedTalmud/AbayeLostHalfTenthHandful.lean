import VerifiedTalmud.Catalog
/-! 24b:11–13. Portions are numbered: 0 the lost half-tenth that was found, 1 the half-tenth set aside in its place, 2 the first half-tenth. Taking the handful from the lost one, its remainder and the first are eaten and the one set aside is not; from the first, neither other is eaten. Even if the handful was taken from any one of them, both others are not eaten, since they all belong to one group. The model shows the first half-tenth eaten on the first view but not on Abaye’s. -/
namespace Talmud.AbayeLostHalfTenthHandful
open Catalog

def paragraph11 : List String := ["וכן", "לענין", "קמיצה", "קמץ", "מן", "האבוד", "שיריו", "וראשון", "נאכלין", "מופרש", "אינו", "נאכל", "קמץ", "מן", "המופרש", "שיריו", "וראשון", "נאכלין", "אבוד", "אינו", "נאכל"]
def paragraph12 : List String := ["קמץ", "מן", "ראשון", "שניהם", "אינן", "נאכלין"]
def paragraph13 : List String := ["אביי", "אמר", "אפילו", "קמץ", "מאחד", "מהן", "שניהן", "אינן", "נאכלין", "מ\"ט", "כולהו", "נמי", "בני", "ביקתא", "דהדדי", "נינהו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev ravaEaten (source portion : Nat) : Bool := source != 2 && (portion == source || portion == 2)
abbrev abayeEaten (source portion : Nat) : Bool := portion == source

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 27).take 3 = ["אביי", "אמר", "אפילו"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 9 = ["קמץ", "מן", "האבוד", "שיריו", "וראשון", "נאכלין", "מופרש", "אינו", "נאכל"]) ∧
    (ravaEaten 0 0 = true ∧ ravaEaten 0 2 = true ∧ ravaEaten 0 1 = false ∧ ravaEaten 2 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 29).take 7 = ["אפילו", "קמץ", "מאחד", "מהן", "שניהן", "אינן", "נאכלין"]) ∧
    (abayeEaten 0 2 = false ∧ ravaEaten 0 2 = true ∧ abayeEaten 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeLostHalfTenthHandful
