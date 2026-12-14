import VerifiedTalmud.Catalog
/-! 4a:27–28. Three kinds of fat, one lapse: a single sin offering, since this prohibition is unlike that of forbidden relations. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. “And performs one … and performs them” makes one liable for each transgression; the second input is one offering per act. -/
namespace Talmud.HaninaSingleSinOfferingForFats
open Catalog

def paragraph27 : List String := ["א\"ר", "חנינא", "מודה", "רבי", "ישמעאל", "לענין", "קרבן", "שאין", "מביא", "אלא", "חטאת", "אחת", "מ\"ט", "דלא", "דמי", "הדין", "לאו", "ללאו", "דעריות"]
def paragraph28 : List String := ["ת\"ר", "ועשה", "אחת", "ועשה", "הנה", "לחייב", "על", "כל", "אחת", "ואחת"]

def words : List String := paragraph27 ++ paragraph28
abbrev sinOfferings (kinds : Nat) (oneLapse : Bool) := if oneLapse then 1 else kinds
abbrev offeringsDue (acts perAct : Nat) := acts * perAct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 4 = ["חנינא", "מודה", "רבי", "ישמעאל"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 3 = ["רבי", "ישמעאל", "לענין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 5 = ["שאין", "מביא", "אלא", "חטאת", "אחת"]) ∧
    (sinOfferings 3 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 20).take 9 = ["ועשה", "אחת", "ועשה", "הנה", "לחייב", "על", "כל", "אחת", "ואחת"]) ∧
    (offeringsDue a 1 = a) := by
  refine ⟨by decide, ?_⟩
  unfold offeringsDue
  omega

end Talmud.HaninaSingleSinOfferingForFats
