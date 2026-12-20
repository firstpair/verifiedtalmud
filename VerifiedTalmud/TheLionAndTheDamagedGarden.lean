import VerifiedTalmud.Catalog
/-! 58a:1, 58a:2–3. Read Rav’s example with the opening explanation. Compare a damaged crop that involuntarily cushioned the animal with a costless voluntary rescue for the same positive gain. Test both offered conditions of the analogy. The garden owner did not volunteer and also suffered a loss. Each difference by itself defeats the combined description of the gratuitous rescue. -/
namespace Talmud.TheLionAndTheDamagedGarden
open Catalog

def paragraph1 : List String := ["לא", "מבעיא", "קאמר", "לא", "מבעיא", "אכלה", "דמשלמת", "מה", "שנהנית", "אבל", "נחבטה", "אימא", "מבריח", "ארי", "מנכסי", "חבירו", "הוא", "ומה", "שנהנית", "נמי", "לא", "משלם", "קמ\"ל"]
def paragraph2 : List String := ["ואימא", "ה\"נ"]
def paragraph3 : List String := ["מבריח", "ארי", "מנכסי", "חבירו", "מדעתו", "הוא", "האי", "לאו", "מדעתו", "אי", "נמי", "מבריח", "ארי", "מנכסי", "חבירו", "לית", "ליה", "פסידא", "האי", "אית", "ליה", "פסידא"]
def context57bp13 : List String := ["נפלה", "לגינה", "ונהנית", "משלמת", "מה", "שנהנית:", "אמר", "רב", "בנחבטה"]
def context57bp16 : List String := ["אלא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def voluntaryDefense (deliberate sufferedLoss : Bool) := deliberate && !sufferedLoss
def charge (gain : Nat) (deliberate sufferedLoss : Bool) :=
  if voluntaryDefense deliberate sufferedLoss then 0 else gain

theorem benefit (gain : Nat) :
    ((context57bp13.drop 6).take 3 = ["אמר", "רב", "בנחבטה"] ∧
     (context57bp16.drop 0).take 1 = ["אלא"] ∧
     (words.drop 3).take 8 = ["לא", "מבעיא", "אכלה", "דמשלמת", "מה", "שנהנית", "אבל", "נחבטה"] ∧
     (words.drop 17).take 6 = ["ומה", "שנהנית", "נמי", "לא", "משלם", "קמ\"ל"]) ∧
    (0 < gain → charge gain true false < charge gain false true ∧ charge gain false true = gain) := by
  refine ⟨by decide, ?_⟩
  simp [charge, voluntaryDefense]

theorem twoAnswers (lost intended : Bool) :
    ((words.drop 23).take 2 = ["ואימא", "ה\"נ"] ∧
     (words.drop 29).take 5 = ["מדעתו", "הוא", "האי", "לאו", "מדעתו"] ∧
     (words.drop 40).take 7 = ["לית", "ליה", "פסידא", "האי", "אית", "ליה", "פסידא"]) ∧
    (voluntaryDefense false lost = false ∧ voluntaryDefense intended true = false ∧ voluntaryDefense true false = true) := by
  refine ⟨by decide, ?_⟩
  cases lost <;> cases intended <;> decide

end Talmud.TheLionAndTheDamagedGarden
