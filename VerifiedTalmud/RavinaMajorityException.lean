import VerifiedTalmud.Catalog
/-! 16b:1–2. Represent Ravina’s distinction using a finite population. Heard counts marriages with publicity and silent those without it. This is a consistency test, not a population estimate. Determine exactly which total counts allow a strict majority with publicity and at least one counterexample. -/
namespace Talmud.RavinaMajorityException
open Catalog

def paragraph1 : List String := ["וזו", "הואיל", "ואין", "לה", "קול", "איתרע", "לה", "רובא"]
def paragraph2 : List String := ["אי", "כל", "הנשאת", "בתולה", "יש", "לה", "קול", "כי", "אתו", "עדים", "מאי", "הוי", "הנך", "סהדי", "שקרי", "נינהו", "אלא", "אמר", "רבינא", "רוב", "הנשאת", "בתולה", "יש", "לה", "קול", "וזו", "הואיל", "ואין", "לה", "קול", "איתרע", "לה", "רובא:"]

def words : List String := paragraph1 ++ paragraph2
def compatible (heard silent : Nat) := silent < heard ∧ 0 < silent

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 26).take 1 = ["רבינא"]) else
  false

theorem textualCase (h s : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 8).take 7 = ["אי", "כל", "הנשאת", "בתולה", "יש", "לה", "קול"] ∧
     (words.drop 27).take 6 = ["רוב", "הנשאת", "בתולה", "יש", "לה", "קול"]) ∧
    (compatible h s ↔ 0 < s ∧ 2*s < h+s) := by
  refine ⟨by decide, ?_⟩
  unfold compatible
  omega

theorem consequence (n : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 33).take 8 = ["וזו", "הואיל", "ואין", "לה", "קול", "איתרע", "לה", "רובא:"]) ∧
    ((∃ h s, h+s = n ∧ compatible h s) ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨h,s,eq,hs,hp⟩
    omega
  · intro hn
    exact ⟨n-1,1,by omega,by unfold compatible; omega⟩

end Talmud.RavinaMajorityException
