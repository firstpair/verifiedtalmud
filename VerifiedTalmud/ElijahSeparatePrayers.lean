import VerifiedTalmud.Catalog
/-! 85b:11. In Elijah’s account at Rabbi’s academy, Abraham, Isaac and Jacob are raised in turn. In discrete time this puts at least two steps between the first and last starts. Elijah gives a reason to avoid all three praying together. That reason alone cannot determine the precise order of the three as related. -/
namespace Talmud.ElijahSeparatePrayers
open Catalog

def words : List String := ["אליהו", "הוה", "שכיח", "במתיבתא", "דרבי", "יומא", "חד", "ריש", "ירחא", "הוה", "נגה", "ליה", "ולא", "אתא", "א\"ל", "מאי", "טעמא", "נגה", "ליה", "למר", "אמר", "ליה", "אדאוקימנא", "לאברהם", "ומשינא", "ידיה", "ומצלי", "ומגנינא", "ליה", "וכן", "ליצחק", "וכן", "ליעקב", "ולוקמינהו", "בהדי", "הדדי", "סברי", "תקפי", "ברחמי", "ומייתי", "ליה", "למשיח", "בלא", "זמניה"]

def together (a i j : Nat) := a = i ∧ i = j
def inTurn (a i j : Nat) := a < i ∧ i < j

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 0).take 1 = ["אליהו"]) else
  if p = «rabi» then decide ((words.drop 3).take 2 = ["במתיבתא", "דרבי"]) else
  if p = «abraham» then decide ((words.drop 23).take 1 = ["לאברהם"]) else
  if p = «isaac» then decide ((words.drop 30).take 1 = ["ליצחק"]) else
  if p = «jacob» then decide ((words.drop 32).take 1 = ["ליעקב"]) else
  false

theorem textualCase (a i j : Nat) :
    (inPassage «elijah» = true ∧
     inPassage «rabi» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 22).take 11 = ["אדאוקימנא", "לאברהם", "ומשינא", "ידיה", "ומצלי", "ומגנינא", "ליה", "וכן", "ליצחק", "וכן", "ליעקב"]) ∧
    (inTurn a i j → a + 2 ≤ j ∧ ¬together a i j) := by
  refine ⟨by decide, ?_⟩
  unfold inTurn together
  omega

theorem consequence (n : Nat) :
    (inPassage «elijah» = true ∧
     inPassage «rabi» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 33).take 3 = ["ולוקמינהו", "בהדי", "הדדי"] ∧
     (words.drop 39).take 5 = ["ומייתי", "ליה", "למשיח", "בלא", "זמניה"]) ∧
    (¬together n n (n+1) ∧ ¬inTurn n n (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold together inTurn
  omega

end Talmud.ElijahSeparatePrayers
