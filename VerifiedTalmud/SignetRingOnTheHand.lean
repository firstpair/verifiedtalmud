import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 62a:15–16. A woman treasurer wears such a ring as her own; the first flag marks that. A wife wears her husband’s signet ring on her hand until she reaches the box; the same holds for a husband taking her ring to the craftsman. -/
namespace Talmud.SignetRingOnTheHand
open Catalog

def paragraph15 : List String := ["אמר", "רבי", "ירמיה", "באשה", "גזברית", "עסקינן", "אמר", "רבה", "(בר", "בר", "חנה", "אמר", "רבי", "יוחנן)", "תרצת", "אשה", "איש", "מאי", "איכא", "למימר"]
def paragraph16 : List String := ["אלא", "אמר", "רבא", "פעמים", "שאדם", "נותן", "לאשתו", "טבעת", "שיש", "עליה", "חותם", "להוליכה", "לקופסא", "ומניחתה", "בידה", "עד", "שמגעת", "לקופסא", "ופעמים", "שהאשה", "נותנת", "לבעלה", "טבעת", "שאין", "עליה", "חותם", "להוליכה", "אצל", "אומן", "לתקן", "ומניחה", "בידו", "עד", "שמגיע", "אצל", "אומן:"]

def words : List String := paragraph15 ++ paragraph16
abbrev usualCarrying (ownOrnament heldForSpouse : Bool) := ownOrnament || heldForSpouse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rava» then decide ((words.drop 21).take 2 = ["אמר", "רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((paragraph15.drop 7).take 4 = ["רבה", "(בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((paragraph15.drop 12).take 2 = ["רבי", "יוחנן)"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 3 = ["באשה", "גזברית", "עסקינן"]) ∧
    (usualCarrying true s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 5 = ["ומניחתה", "בידה", "עד", "שמגעת", "לקופסא"]) ∧
    (usualCarrying false s = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SignetRingOnTheHand
