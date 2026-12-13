import VerifiedTalmud.Catalog
/-! 6a:6. The account gives Rabbi Abbahu a unique intermediate place between Rabbi Yitzḥak’s report and its two final recipients. In the recorded chain both Rabbi Ammi and Rabbi Assi are reached after the second report, neither after the first. -/
namespace Talmud.AbbahuWineMessageRoute
open Catalog

def words : List String := ["רבי", "יצחק", "בן", "יוסף", "שדריה", "רבי", "אבהו", "לאתויי", "חמרא", "מבי", "כותאי", "אשכחיה", "ההוא", "סבא", "א\"ל", "לית", "כאן", "שומרי", "תורה", "הלך", "רבי", "יצחק", "וספר", "דברים", "לפני", "רבי", "אבהו", "והלך", "רבי", "אבהו", "וספר", "דברים", "לפני", "רבי", "אמי", "ורבי", "אסי", "ולא", "זזו", "משם", "עד", "שעשאום", "עובדי", "כוכבים", "גמורין"]

inductive Node where | messenger | abbahu | ammi | assi deriving DecidableEq
def reports (x y : Node) := (x = .messenger ∧ y = .abbahu) ∨ (x = .abbahu ∧ (y = .ammi ∨ y = .assi))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-ammi» then decide ((words.drop 33).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 35).take 2 = ["ורבי", "אסי"]) else
  false

theorem textualCase (x : Node) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 19).take 18 = ["הלך", "רבי", "יצחק", "וספר", "דברים", "לפני", "רבי", "אבהו", "והלך", "רבי", "אבהו", "וספר", "דברים", "לפני", "רבי", "אמי", "ורבי", "אסי"]) ∧
    ((reports .messenger x ∧ reports x .ammi ∧ reports x .assi) ↔ x = .abbahu) := by
  refine ⟨by decide, ?_⟩
  cases x <;> unfold reports <;> decide

theorem consequence (x : Node) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 27).take 10 = ["והלך", "רבי", "אבהו", "וספר", "דברים", "לפני", "רבי", "אמי", "ורבי", "אסי"] ∧
     (words.drop 37).take 8 = ["ולא", "זזו", "משם", "עד", "שעשאום", "עובדי", "כוכבים", "גמורין"]) ∧
    (reports .abbahu x ↔ (x = .ammi ∨ x = .assi) ∧ ¬ reports .messenger x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> unfold reports <;> decide

end Talmud.AbbahuWineMessageRoute
