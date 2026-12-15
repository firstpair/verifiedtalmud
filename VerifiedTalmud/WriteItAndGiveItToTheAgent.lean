import VerifiedTalmud.Catalog
/-! 63b:21–22. The first flag marks that the witnesses gave the bill of divorce to the agent, the second that the husband only spared them the trouble of delivering it. If he dismissed them, their role ends once they give it to the agent. Rava and Rav Naḥman are the Amoraim. Ravina’s further question to Rav Ashi is left standing: one unresolved dilemma (teiku). Rav Ashi is the Amora; Ravina is not named here. -/
namespace Talmud.WriteItAndGiveItToTheAgent
open Catalog

def paragraph21 : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "כתבו", "ותנו", "לשליח", "מהו", "סלוקי", "סליק", "להו", "או", "דילמא", "לטירחא", "דידהו", "חייש"]
def paragraph22 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ויוליך", "לה", "מהו", "תיקו:"]

def words : List String := paragraph21 ++ paragraph22
abbrev witnessesDismissed (gaveToAgent concernedForTrouble : Bool) : Bool := gaveToAgent && !concernedForTrouble
abbrev unresolved (dilemmas : Nat) : Nat := dilemmas

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["מרב", "נחמן"]) else
  if p = «rav-ashi» then decide ((words.drop 19).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 8 = ["סלוקי", "סליק", "להו", "או", "דילמא", "לטירחא", "דידהו", "חייש"]) ∧
    (witnessesDismissed true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 3 = ["ויוליך", "לה", "מהו"]) ∧
    (unresolved 1 = n → n = 1) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [unresolved] at h
  omega

end Talmud.WriteItAndGiveItToTheAgent
