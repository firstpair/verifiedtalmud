import VerifiedTalmud.Catalog
/-! 57b:4–5. After application from the identified vessels, compare Rav Pappa’s fitness condition at 57b:6 with Rav Huna son of Rav Yehoshua’s deliberate rejection condition at 57b:7. Each is modeled under the presumption it qualifies. Rejection sends the portion to the channel. The proposed tests agree on this outcome only when inability and an active rejection coincide. -/
namespace Talmud.TheUnusedMixtureAndTheTwoTests
open Catalog

def paragraph4 : List String := ["מקצת", "דמים", "נתערבו", "לו", "ומקצת", "דמים", "לא", "נתערבו", "[לו]", "פשיטא", "כי", "יהיב", "מודאין", "יהיב"]
def paragraph5 : List String := ["מיהו", "הנך", "שירים", "הוו", "וליסוד", "אזלי", "או", "דילמא", "דחויין", "הוו", "ואזלי", "לאמה"]

def words : List String := paragraph4 ++ paragraph5
def context57bp6 : List String := ["אמר", "רב", "פפא", "אפילו", "למאן", "דאמר", "כוס", "אחד", "עושה", "חבירו", "שירים", "הני", "מילי", "היכא", "דאי", "בעי", "למיתב", "מצי", "יהיב", "אבל", "האי", "דאי", "בעי", "למיתב", "לא", "מצי", "יהיב", "לא"]
def context57bp7 : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "יהושע", "לרב", "פפא", "אדרבה", "אפילו", "למאן", "דאמר", "כוס", "אחד", "עושה", "חבירו", "דחוי", "הני", "מילי", "דדחייה", "בידים", "אבל", "היכא", "דלא", "דחייה", "בידים", "לא"]
abbrev remainder2031 (useFitness usable rejected : Bool) := if useFitness then usable else !rejected
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context57bp6.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context57bp7.drop 2).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (u r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 10).take 4 = ["כי", "יהיב", "מודאין", "יהיב"] ∧
     (words.drop 14).take 6 = ["מיהו", "הנך", "שירים", "הוו", "וליסוד", "אזלי"]) ∧
    ((!remainder2031 true u r && remainder2031 false u r) = true ↔ u = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases r <;> decide

theorem consequence (u r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 20).take 6 = ["או", "דילמא", "דחויין", "הוו", "ואזלי", "לאמה"]) ∧
    ((remainder2031 true u r || remainder2031 false u r) = false ↔ u = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases r <;> decide

end Talmud.TheUnusedMixtureAndTheTwoTests
