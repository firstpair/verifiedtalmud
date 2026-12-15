import VerifiedTalmud.Catalog
/-! 23a:1–2. The first flag says the vow is the husband’s own, made with “I am a nazirite, and you?”, the second that he annulled; he annuls hers and his own stands. The first flag says she drank, the second that her husband had annulled; Rabbi Yehuda has her receive lashes for rebelliousness even then. -/
namespace Talmud.NaziriteWifeAndTheBlowsOfRebellion
open Catalog

def paragraph1 : List String := ["ומתניתין", "כגון", "דאמר", "לה", "הריני", "נזיר", "ואת", "מאי", "משום", "הכי", "מיפר", "את", "שלה", "ושלו", "קיים:"]
def paragraph2 : List String := ["מתני'", "האשה", "שנדרה", "בנזיר", "והיתה", "שותה", "ביין", "ומטמאה", "למתים", "ה\"ז", "סופגת", "את", "הארבעים", "הפר", "לה", "בעלה", "והיא", "לא", "ידעה", "שהפר", "לה", "בעלה", "והיתה", "שותה", "ביין", "ומטמאה", "למתים", "אינה", "סופגת", "את", "הארבעים", "רבי", "יהודה", "אומר", "אם", "אינה", "סופגת", "את", "הארבעים", "תספוג", "מכת", "מרדות:"]

def words : List String := paragraph1 ++ paragraph2
abbrev standsAfterAnnul (husbandsOwn annulled : Bool) : Bool := husbandsOwn || !annulled
abbrev punished (p : Person) (drank annulled : Bool) : Bool := drank && (!annulled || decide (p = «rabbi-yehudah-b-ilai»))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 5 = ["מיפר", "את", "שלה", "ושלו", "קיים:"]) ∧
    (standsAfterAnnul a b = true ↔ (a = true ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 54).take 3 = ["תספוג", "מכת", "מרדות:"]) ∧
    (punished «rabbi-yehudah-b-ilai» a b = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NaziriteWifeAndTheBlowsOfRebellion
