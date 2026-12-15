import VerifiedTalmud.Catalog
/-! 59b:2–3. The first flag marks his hand being held, the second the wine being stirred. Holding his hand so he does not stir the wine saves it. The first flag marks payment from the libating gentile himself, the second deliberate libation. Though he may not sell it to another gentile, he may take its value from that gentile, who destroyed it. -/
namespace Talmud.EtrogInTheWineBarrel
open Catalog

def paragraph2 : List String := ["ההוא", "אתרוגא", "דנפל", "לחביתא", "דחמרא", "אידרי", "עובד", "כוכבים", "ושקליה", "אמר", "להו", "רב", "אשי", "נקטוה", "לידיה", "כי", "היכי", "דלא", "לשכשיך", "ביה", "וברצוה", "עד", "דשייפא"]
def paragraph3 : List String := ["אמר", "רב", "אשי", "האי", "עובד", "כוכבים", "דנסכיה", "לחמרא", "דישראל", "בכוונה", "אע\"ג", "דלזבוניה", "לעובד", "כוכבים", "אחרינא", "אסור", "שרי", "ליה", "למישקל", "דמיה", "מההוא", "עובד", "כוכבים", "מאי", "טעמא", "מיקלא", "קלייה"]

def words : List String := paragraph2 ++ paragraph3
abbrev wineSaved (handHeld shaken : Bool) : Bool := handHeld && !shaken
abbrev mayCollect (fromLibator intentional : Bool) : Bool := fromLibator && intentional

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 23).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 7 = ["נקטוה", "לידיה", "כי", "היכי", "דלא", "לשכשיך", "ביה"]) ∧
    (wineSaved true false = true ∧ wineSaved h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 39).take 7 = ["שרי", "ליה", "למישקל", "דמיה", "מההוא", "עובד", "כוכבים"]) ∧
    (mayCollect true true = true ∧ mayCollect false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EtrogInTheWineBarrel
