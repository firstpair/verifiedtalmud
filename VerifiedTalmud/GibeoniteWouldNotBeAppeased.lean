import VerifiedTalmud.Catalog
/-! 79a:1–2. Twelve months of mourning had long passed, and a eulogy after more than twelve months is not the way. The first flag marks an offer of silver and gold, the second the handing over of seven of Saul’s sons. They refused money and demanded seven men. -/
namespace Talmud.GibeoniteWouldNotBeAppeased
open Catalog

def paragraph1 : List String := ["תריסר", "ירחי", "שתא", "ולא", "דרכיה", "למספדיה"]
def paragraph2 : List String := ["נתינים", "ניקרינהו", "ונפייסינהו", "(שמואל", "ב", "כא,", "ב)", "ויקרא", "המלך", "לגבעונים", "ויאמר", "אליהם", "מה", "אעשה", "לכם", "ובמה", "אכפר", "וברכו", "את", "נחלת", "ה'", "ויאמרו", "לו", "הגבעונים", "אין", "לנו", "כסף", "וזהב", "עם", "שאול", "ועם", "ביתו", "ואין", "לנו", "איש", "וגו'", "יותן", "לנו", "שבעה", "אנשים", "מבניו", "והוקענום", "לה'", "וגו'", "מיפייס", "ולא", "פייסינהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev lateForEulogy (monthsSinceDeath : Nat) : Bool := decide (12 < monthsSinceDeath)
abbrev appeased (silverGold sevenMen : Bool) : Bool := sevenMen

def inPassage (p : Person) : Bool :=
  if p = «king-saul» then decide ((words.drop 34).take 2 = ["עם", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «king-saul» = true ∧
     (words.drop 0).take 3 = ["תריסר", "ירחי", "שתא"]) ∧
    (lateForEulogy 13 = true ∧ lateForEulogy 12 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «king-saul» = true ∧
     (words.drop 30).take 4 = ["אין", "לנו", "כסף", "וזהב"]) ∧
    (appeased s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GibeoniteWouldNotBeAppeased
