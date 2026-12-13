import VerifiedTalmud.Catalog
/-! 28a:4. For integral property units, the upper limit implied by retaining some property is attained precisely when one unit remains. This models only the restriction on devoting everything. For the restraint urged by Rabbi Elazar ben Azarya, preserving a remainder at both stages is equivalent to preserving one after the combined gift. -/
namespace Talmud.EliezerAndTheLastPossession
open Catalog

def words : List String := ["יכול", "לא", "יחרים", "ואם", "החרים", "יהו", "מוחרמין", "ת\"ל", "אך", "דברי", "רבי", "אליעזר", "אמר", "ר\"א", "בן", "עזריה", "מה", "אם", "לגבוה", "אין", "אדם", "רשאי", "להחרים", "כל", "נכסיו", "על", "אחת", "כמה", "וכמה", "שיהא", "אדם", "חס", "על", "נכסיו"]

def partialGift (wealth gift : Nat) := gift < wealth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 13).take 3 = ["ר\"א", "בן", "עזריה"]) else
  false

theorem textualCase (w g : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 16).take 9 = ["מה", "אם", "לגבוה", "אין", "אדם", "רשאי", "להחרים", "כל", "נכסיו"]) ∧
    ((partialGift w g ∧ ¬ partialGift w (g+1)) ↔ w = g+1) := by
  refine ⟨by decide, ?_⟩
  unfold partialGift
  omega

theorem consequence (w a b : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 25).take 9 = ["על", "אחת", "כמה", "וכמה", "שיהא", "אדם", "חס", "על", "נכסיו"]) ∧
    ((partialGift w a ∧ partialGift (w-a) b) ↔ partialGift w (a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold partialGift
  omega

end Talmud.EliezerAndTheLastPossession
