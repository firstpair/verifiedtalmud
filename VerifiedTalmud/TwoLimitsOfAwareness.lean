import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 152b:2. Rabbi Abbahu gives the earlier limit. The later view alone applies after the tomb is sealed and before decomposition. The dispute is transmitted without assigning the two positions individually. A time satisfying only the later limit exists exactly when sealing precedes decomposition. -/
namespace Talmud.TwoLimitsOfAwareness
open Catalog

def words : List String := ["א\"ר", "אבהו", "כל", "שאומרים", "בפני", "המת", "יודע", "עד", "שיסתם", "הגולל", "פליגי", "בה", "רבי", "חייא", "ור\"ש", "ברבי", "חד", "אמר", "עד", "שיסתם", "הגולל", "וחד", "אמר", "עד", "שיתעכל", "הבשר"]

def early (sealedT now : Nat) := now < sealedT
def late (decay now : Nat) := now < decay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 12).take 2 = ["רבי", "חייא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 14).take 2 = ["ור\"ש", "ברבי"]) else
  false

theorem textualCase (s d t : Nat) :
    (participant «rabbi-shimon-b-rabbi» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 2).take 8 = ["כל", "שאומרים", "בפני", "המת", "יודע", "עד", "שיסתם", "הגולל"] ∧
     (words.drop 16).take 10 = ["חד", "אמר", "עד", "שיסתם", "הגולל", "וחד", "אמר", "עד", "שיתעכל", "הבשר"]) ∧
    ((late d t ∧ ¬ early s t) ↔ s ≤ t ∧ t < d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold early late
  omega

theorem consequence (s d : Nat) :
    (participant «rabbi-shimon-b-rabbi» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 16).take 10 = ["חד", "אמר", "עד", "שיסתם", "הגולל", "וחד", "אמר", "עד", "שיתעכל", "הבשר"]) ∧
    ((∃ t, late d t ∧ ¬ early s t) ↔ s < d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold late early
  constructor
  · rintro ⟨t,h,k⟩; omega
  · intro h; exact ⟨s,h,by omega⟩

end Talmud.TwoLimitsOfAwareness
