import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 52a:14. They quarreled every Friday at twilight; Rabbi Meir held them back one twilight a week for three weeks. The flags mark the habitual quarrel and that peace was made. Once Rabbi Meir made peace, the inciter was driven out of his house. -/
namespace Talmud.RabbiMeirAndTheQuarrelingPair
open Catalog

def words : List String := ["הנהו", "בי", "תרי", "דאיגרי", "בהו", "שטן", "דכל", "בי", "שמשי", "הוו", "קא", "מינצו", "בהדי", "הדדי", "איקלע", "רבי", "מאיר", "להתם", "עכבינהו", "תלתא", "בי", "שמשי", "עד", "דעבד", "להו", "שלמא", "שמעיה", "דקאמר", "ווי", "דאפקיה", "ר'", "מאיר", "לההוא", "גברא", "מביתיה:"]

abbrev twilightsHeld (weeks perWeek : Nat) : Nat := weeks * perWeek
abbrev satanStays (quarrel peaceMade : Bool) : Bool := quarrel && !peaceMade

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 3 = ["איקלע", "רבי", "מאיר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «satan» then decide ((words.drop 5).take 1 = ["שטן"]) else
  false

theorem textualCase (w : Nat) :
    (participant «satan» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 4 = ["עכבינהו", "תלתא", "בי", "שמשי"]) ∧
    (twilightsHeld w 1 = 3 ↔ w = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold twilightsHeld
  omega

theorem consequence (p : Bool) :
    (participant «satan» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 6 = ["ווי", "דאפקיה", "ר'", "מאיר", "לההוא", "גברא"]) ∧
    (satanStays true true = false ∧ satanStays true false = true ∧ satanStays false p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RabbiMeirAndTheQuarrelingPair
