import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 45a:7. Rav Ḥanan bar Abba says he may not. Voices are measured as numbers. Together means at the same level, not one step above. -/
namespace Talmud.AmenNotLouderThanBlessing
open Catalog

def words : List String := ["אמר", "רב", "חנן", "בר", "אבא", "מנין", "לעונה", "אמן", "שלא", "יגביה", "קולו", "יותר", "מן", "המברך", "שנאמר", "גדלו", "לה'", "אתי", "ונרוממה", "שמו", "יחדו"]

abbrev properAmen (amenVoice blessingVoice : Nat) : Prop := amenVoice ≤ blessingVoice

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan-b-abba» then decide ((words.drop 1).take 4 = ["רב", "חנן", "בר", "אבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-hanan-b-abba» = true ∧
     (words.drop 8).take 6 = ["שלא", "יגביה", "קולו", "יותר", "מן", "המברך"]) ∧
    (a > b → ¬ properAmen a b) := by
  refine ⟨by decide, ?_⟩
  unfold properAmen
  omega

theorem consequence (b : Nat) :
    (inPassage «rav-hanan-b-abba» = true ∧
     (words.drop 18).take 3 = ["ונרוממה", "שמו", "יחדו"]) ∧
    (properAmen b b ∧ ¬ properAmen (b + 1) b) := by
  refine ⟨by decide, ?_⟩
  unfold properAmen
  omega

end Talmud.AmenNotLouderThanBlessing
