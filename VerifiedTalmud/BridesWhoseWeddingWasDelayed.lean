import VerifiedTalmud.Catalog
/-! 2b:1–2. The first flag marks that the set time arrived, the second that the delay came from her in a way she could have avoided. Then the delay is attributed to her and she does not eat from his food. The flags are as before. The mishna says “they were not married”, in the passive, so even when the delay came from her side, as with unexpected menstruation, the brides eat from his food once the time arrives. -/
namespace Talmud.BridesWhoseWeddingWasDelayed
open Catalog

def paragraph1 : List String := ["דלא", "מציא", "אמרה", "ליה", "נסתחפה", "שדהו", "כי", "תיבעי", "לך", "שלא", "בשעת", "ווסתה", "מאי", "כיון", "דלא", "בשעת", "ווסתה", "הויא", "מציא", "אמרה", "ליה", "נסתחפה", "שדהו", "או", "דלמא", "כיון", "דאיכא", "נשי", "דקא", "משנייא", "ווסתייהו", "כשעת", "ווסתה", "דמי"]
def paragraph2 : List String := ["פשיט", "רב", "אחאי", "הגיע", "זמן", "ולא", "נישאו", "אוכלות", "משלו", "ואוכלות", "בתרומה", "לא", "נשאו", "לא", "קתני", "אלא", "לא", "נישאו"]

def words : List String := paragraph1 ++ paragraph2
abbrev eatsFromHim (timeArrived avoidableByHer : Bool) : Bool := timeArrived && !avoidableByHer

def inPassage (p : Person) : Bool :=
  if p = «rav-achai» then decide ((words.drop 34).take 3 = ["פשיט", "רב", "אחאי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-achai» = true ∧
     (words.drop 4).take 2 = ["נסתחפה", "שדהו"]) ∧
    (eatsFromHim t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-achai» = true ∧
     (words.drop 45).take 7 = ["לא", "נשאו", "לא", "קתני", "אלא", "לא", "נישאו"]) ∧
    (eatsFromHim true false = true ∧ eatsFromHim false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BridesWhoseWeddingWasDelayed
