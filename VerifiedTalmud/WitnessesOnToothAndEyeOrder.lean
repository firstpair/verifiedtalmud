import VerifiedTalmud.Catalog
/-! 73b:10–12. If the tooth was knocked out first and then the eye blinded, the master owes the value of the eye; if the eye came first, only the value of the tooth. The flag marks that the eye came first; the values are free. The flags mark that the first pair contradicts the middle pair and that the master himself says so. The master is pleased with what is said only when both hold. -/
namespace Talmud.WitnessesOnToothAndEyeOrder
open Catalog

def paragraph10 : List String := ["ועוד", "דמי", "כוליה", "עבד", "לרב", "בעי", "לשלומי", "ועוד", "שהרי", "הרב", "אומר", "כן", "הרב", "מי", "ניחא", "ליה"]
def paragraph11 : List String := ["אלא", "לאו", "כגון", "דאתו", "בי", "תרי", "ואמרי", "הפיל", "את", "שינו", "סימא", "את", "עינו", "דבעי", "מיתיב", "ליה", "הרב", "דמי", "עינו", "ואתו", "בי", "תרי", "מציעאי", "ואמרי", "עינו", "והדר", "שינו", "דלא", "בעי", "למיתב", "ליה", "אלא", "דמי", "שינו", "דקא", "מכחשי", "ליה", "קמאי", "למציעאי"]
def paragraph12 : List String := ["והיינו", "שהרי", "הרב", "אומר", "כן", "דניחא", "ליה", "במאי", "דקאמרי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev masterOwes (eyeFirst : Bool) (eyeValue toothValue : Nat) : Nat := if eyeFirst then toothValue else eyeValue
abbrev masterPleased (pairsContradict mastersClaim : Bool) : Bool := pairsContradict && mastersClaim

theorem textualCase (e t : Nat) :
    ((words.drop 23).take 6 = ["הפיל", "את", "שינו", "סימא", "את", "עינו"]) ∧
    (masterOwes false e t = e ∧ masterOwes true e t = t) := by
  refine ⟨by decide, ?_⟩
  simp [masterOwes]

theorem consequence (c m : Bool) :
    ((words.drop 60).take 4 = ["דניחא", "ליה", "במאי", "דקאמרי"]) ∧
    (masterPleased c m = true ↔ c = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.WitnessesOnToothAndEyeOrder
