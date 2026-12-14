import VerifiedTalmud.Catalog
/-! 35b:5–6. The flags mark the reason that handling makes it susceptible to impurity, and a case where the outer peel was left out of the teruma. When the whole fruit is teruma both reasons apply. If the outer peel was excluded, the concern of spoiling the teruma falls away, while the concern of making it susceptible remains. -/
namespace Talmud.EtrogOfPureTeruma
open Catalog

def paragraph5 : List String := ["ושל", "תרומה", "טהורה", "לא", "יטול:", "פליגי", "בה", "ר'", "אמי", "ור'", "אסי", "חד", "אמר", "מפני", "שמכשירה", "וחד", "אמר", "מפני", "שמפסידה"]
def paragraph6 : List String := ["מאי", "בינייהו", "כגון", "שקרא", "עליה", "שם", "חוץ", "מקליפתה", "חיצונה", "למ\"ד", "מפני", "שמכשירה", "איכא", "למ\"ד", "מפני", "שמפסידה", "ליכא:"]

def words : List String := paragraph5 ++ paragraph6
abbrev shouldNotTake (susceptibilityReason peelExcluded : Bool) := susceptibilityReason || !peelExcluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 2 = ["ר'", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 9).take 2 = ["ור'", "אסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 11).take 8 = ["חד", "אמר", "מפני", "שמכשירה", "וחד", "אמר", "מפני", "שמפסידה"]) ∧
    (shouldNotTake s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 25).take 3 = ["חוץ", "מקליפתה", "חיצונה"]) ∧
    (shouldNotTake s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EtrogOfPureTeruma
