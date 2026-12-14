import VerifiedTalmud.Catalog
/-! 15b:1–2. People would confuse it with the ratification of ordinary documents, where three quarters of the money would then rest on one witness. The first flag says the agent testifies to a signature, the second that such confusion is possible. Had the agent alone said the whole declaration it would be valid; can it be invalid now that another joins him? The model sets the two results side by side. -/
namespace Talmud.AgentSignatureRavAshi
open Catalog

def paragraph1 : List String := ["הוא", "ואחר", "מעידין", "על", "חתימת", "יד", "שני", "פסול", "מאי", "טעמא", "אתו", "לאיחלופי", "בקיום", "שטרות", "דעלמא", "וקא", "נפיק", "נכי", "ריבעא", "דממונא", "אפומא", "דחד", "סהדא"]
def paragraph2 : List String := ["מתקיף", "לה", "רב", "אשי", "מי", "איכא", "מידי", "דאילו", "מסיק", "ליה", "איהו", "לכוליה", "דיבורא", "כשר", "השתא", "דאיכא", "חד", "בהדיה", "פסול"]

def words : List String := paragraph1 ++ paragraph2
abbrev invalidGet (agentTestifies confusionRisk : Bool) : Bool := agentTestifies && confusionRisk
abbrev validAlone (agentSaysAll helper : Bool) : Bool := agentSaysAll || helper

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 23).take 4 = ["מתקיף", "לה", "רב", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["אתו", "לאיחלופי", "בקיום", "שטרות", "דעלמא"]) ∧
    (invalidGet true true = true ∧ invalidGet false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 27).take 10 = ["מי", "איכא", "מידי", "דאילו", "מסיק", "ליה", "איהו", "לכוליה", "דיבורא", "כשר"]) ∧
    (validAlone true false = true ∧ invalidGet true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentSignatureRavAshi
