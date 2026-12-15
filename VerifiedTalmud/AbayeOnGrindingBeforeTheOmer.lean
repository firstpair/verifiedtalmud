import VerifiedTalmud.Catalog
/-! 68a:1–3. Since he was permitted to harvest only by picking by hand, he will remember. The flag marks the atypical manner; stage 0 is harvesting. Grinding too is done atypically, with a hand mill, and sifting on top of the sieve, so stages 1 and 2 also remind him. -/
namespace Talmud.AbayeOnGrindingBeforeTheOmer
open Catalog

def paragraph1 : List String := ["מתוך", "שלא", "היתרתה", "לו", "אלא", "על", "ידי", "קיטוף", "זכור", "הוא"]
def paragraph2 : List String := ["אמר", "ליה", "אביי", "תינח", "קצירה", "טחינה", "והרקדה", "מאי", "איכא", "למימר"]
def paragraph3 : List String := ["הא", "לא", "קשיא", "טחינה", "בריחיא", "דידא", "הרקדה", "על", "גבי", "נפה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev reminded (atypical : Bool) (stage : Nat) : Bool := atypical && decide (stage < 3)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 7 = ["שלא", "היתרתה", "לו", "אלא", "על", "ידי", "קיטוף"]) ∧
    (reminded true 0 = true ∧ reminded false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 23).take 7 = ["טחינה", "בריחיא", "דידא", "הרקדה", "על", "גבי", "נפה"]) ∧
    (reminded true 1 = true ∧ reminded true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeOnGrindingBeforeTheOmer
