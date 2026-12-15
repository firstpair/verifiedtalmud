import VerifiedTalmud.Catalog
/-! 25a:14–15. The first flag marks coins with room for a wood chip between them, the second that the chip lifts them all at once. The question is resolved by the rule that follows. The flags are as before. If a chip inserted between them lifts them together, the finder must announce; otherwise not. -/
namespace Talmud.CoinsInAChainOrARow
open Catalog

def paragraph14 : List String := ["בעי", "ר'", "ירמיה", "כשיר", "מהו", "כשורה", "מהו", "כחצובה", "מהו", "כסולם", "מהו"]
def paragraph15 : List String := ["פשוט", "מהא", "חדא", "דאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "כל", "שאילו", "מכניס", "לה", "קיסם", "ביניהן", "ונוטלם", "בבת", "אחת", "חייב", "להכריז"]

def words : List String := paragraph14 ++ paragraph15
abbrev mustAnnounce (stickFits liftedTogether : Bool) : Bool := stickFits && liftedTogether

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["בעי", "ר'", "ירמיה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 3 = ["דאמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 17).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 7 = ["בעי", "ר'", "ירמיה", "כשיר", "מהו", "כשורה", "מהו"]) ∧
    (mustAnnounce true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 21).take 11 = ["כל", "שאילו", "מכניס", "לה", "קיסם", "ביניהן", "ונוטלם", "בבת", "אחת", "חייב", "להכריז"]) ∧
    (mustAnnounce s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CoinsInAChainOrARow
