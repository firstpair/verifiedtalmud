import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 108b:9. With true standing for sinking, Abaye’s reading rules out a contrast between the person and beam at the Dead Sea. The contrast in his explanation concerns other waters. This is a model of his argument. Within the four claims in Abaye’s explanation, changing the location changes the reported result for the person alone. -/
namespace Talmud.TheBeamInAbayesReply
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "מעולם", "לא", "טבע", "גברא", "בימא", "דסדום", "אמר", "רב", "יוסף", "הפוכה", "סדום", "והפוכה", "מילה", "גברא", "הוא", "דלא", "טבע", "כשורא", "טבע", "אמר", "ליה", "אביי", "לא", "מיבעיא", "קאמר", "לא", "מבעיא", "כשורא", "דאפילו", "בכל", "מימות", "שבעולם", "לא", "טבע", "אלא", "אפילו", "גברא", "דטבע", "בכל", "מימות", "שבעולם", "בימא", "דסדום", "לא", "טבע", "למאי", "נפקא", "מינה", "כי", "הא", "דרבין", "הוה", "שקיל", "ואזיל", "אחוריה", "דרבי", "ירמיה", "אגודא", "דימא", "דסדום", "אמר", "ליה", "מהו", "למימשי", "מהני", "מיא", "בשבת", "א\"ל", "שפיר", "דמי"]

def observations (beamElse personElse beamHere personHere : Bool) := !beamElse && personElse && !beamHere && !personHere

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 26).take 1 = ["אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «ravin» then decide ((words.drop 55).take 1 = ["דרבין"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 60).take 2 = ["דרבי", "ירמיה"]) else
  false

theorem textualCase (b p x y : Bool) :
    (participant «rav-dimi» = true ∧
     participant «ravin» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 6 = ["גברא", "הוא", "דלא", "טבע", "כשורא", "טבע"] ∧
     (words.drop 30).take 9 = ["לא", "מבעיא", "כשורא", "דאפילו", "בכל", "מימות", "שבעולם", "לא", "טבע"]) ∧
    (observations b p x y = true → (x = y ∧ b ≠ p))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> cases x <;> cases y <;> decide

theorem consequence (b p x y : Bool) :
    (participant «rav-dimi» = true ∧
     participant «ravin» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 39).take 11 = ["אלא", "אפילו", "גברא", "דטבע", "בכל", "מימות", "שבעולם", "בימא", "דסדום", "לא", "טבע"]) ∧
    (observations b p x y = true → ∀ isPerson : Bool, ((if isPerson then p else b) ≠ (if isPerson then y else x) ↔ isPerson = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> cases x <;> cases y <;> decide

end Talmud.TheBeamInAbayesReply
