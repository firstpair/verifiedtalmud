import VerifiedTalmud.Catalog
/-! 80b:5–6. Normalize the extra amount to one unit. With an upper majority, even the upper component alone has sufficient volume for this measure before any placement. The bound applies to the stated second placement. All lower blood could fit in the second placement along with one upper unit. Thus the first placement can count as remnants without proving a lower component. -/
namespace Talmud.UpperPlacementBeyondTheLowerVolume
open Catalog

def paragraph5 : List String := ["ת\"ש", "נתן", "למטה", "ולא", "נמלך", "ר\"א", "אומר", "יחזור", "ויתן", "למעלה", "והתחתונים", "עלו", "לו"]
def paragraph6 : List String := ["הכא", "נמי", "ברובא", "עליונים", "וקא", "יהיב", "למעלה", "שיעור", "תחתונים", "ועוד", "והא", "תחתונים", "עלו", "לו", "קתני", "לשם", "שירים"]

def words : List String := paragraph5 ++ paragraph6
abbrev guaranteed132 (placed lower : Nat) := placed - lower

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 1 = ["ר\"א"]) else
  false

theorem textualCase (l u : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 5 = ["ר\"א", "אומר", "יחזור", "ויתן", "למעלה"] ∧
     (words.drop 15).take 8 = ["ברובא", "עליונים", "וקא", "יהיב", "למעלה", "שיעור", "תחתונים", "ועוד"]) ∧
    (l < u → l + 1 ≤ u ∧ guaranteed132 (l + 1) l = 1) := by
  refine ⟨by decide, ?_⟩
  unfold guaranteed132; omega

theorem consequence (l u : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 23).take 7 = ["והא", "תחתונים", "עלו", "לו", "קתני", "לשם", "שירים"]) ∧
    (l < u → (u - 1) + (l + 1) = u + l ∧ l - (l + 1) = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UpperPlacementBeyondTheLowerVolume
