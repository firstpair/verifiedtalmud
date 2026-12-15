import VerifiedTalmud.Catalog
/-! 70a:8–9. The first flag marks that he could have claimed an accident, the second that the depositor holds the document. Because he could have said it was lost by accident, he is believed. The flags are as before. Even if he claimed an accident, the depositor could not say “your document is in my hand”, so the document does not defeat the argument. -/
namespace Talmud.DepositWithADocument
open Catalog

def paragraph8 : List String := ["בעא", "מיניה", "רב", "עמרם", "מרב", "חסדא", "המפקיד", "אצל", "חבירו", "בשטר", "ואמר", "לו", "החזרתים", "לך", "מהו", "מי", "אמרינן", "מיגו", "דאי", "בעי", "אמר", "נאנסו", "מהימן", "השתא", "נמי", "מהימן", "או", "דלמא", "אמר", "ליה", "שטרך", "בידי", "מאי", "בעי", "אמר", "ליה", "מהימן"]
def paragraph9 : List String := ["ולימא", "ליה", "שטרך", "בידי", "מאי", "בעי", "אמר", "ליה", "וליטעמיך", "וכי", "א\"ל", "נאנסו", "מי", "מצי", "א\"ל", "שטרך", "בידי", "מאי", "בעי", "אמר", "ליה"]

def words : List String := paragraph8 ++ paragraph9
abbrev bailiffBelieved (migo documentInHand : Bool) : Bool := migo

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 2).take 3 = ["רב", "עמרם", "מרב"]) else
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["מרב", "חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 17).take 6 = ["מיגו", "דאי", "בעי", "אמר", "נאנסו", "מהימן"]) ∧
    (bailiffBelieved true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 48).take 3 = ["נאנסו", "מי", "מצי"]) ∧
    (bailiffBelieved m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DepositWithADocument
