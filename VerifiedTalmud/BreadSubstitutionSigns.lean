import VerifiedTalmud.Catalog
/-! 39b:1–2. The bread examples allow recognition by either temperature or grain. Assume the passage’s deterrence premise. A seal supplies an otherwise missing ground precisely when neither difference is visible. -/
namespace Talmud.BreadSubstitutionSigns
open Catalog

def paragraph1 : List String := ["אסורין", "בחותם", "אחד", "חילתית", "מורייס", "פת", "גבינה", "מותרין", "בחותם", "אחד"]
def paragraph2 : List String := ["פת", "למאי", "ניחוש", "לה", "אי", "משום", "איחלופי", "קרירא", "בחמימא", "מידע", "ידיע", "דחיטי", "בדשערי", "נמי", "מידע", "ידיע", "אי", "כי", "הדדי", "כיון", "דאיכא", "חותם", "אחד", "לא", "טרח", "ומזייף"]

def words : List String := paragraph1 ++ paragraph2
abbrev detectable (temp grain : Bool) := temp || grain
abbrev covered (temp grain sealedBread : Bool) := detectable temp grain || sealedBread

theorem textualCase (t g : Bool) :
    ((words.drop 17).take 4 = ["קרירא", "בחמימא", "מידע", "ידיע"] ∧
     (words.drop 21).take 5 = ["דחיטי", "בדשערי", "נמי", "מידע", "ידיע"]) ∧
    (detectable t g = false ↔ t = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

theorem consequence (t g : Bool) :
    ((words.drop 26).take 10 = ["אי", "כי", "הדדי", "כיון", "דאיכא", "חותם", "אחד", "לא", "טרח", "ומזייף"]) ∧
    (covered t g true ≠ covered t g false ↔ t = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

end Talmud.BreadSubstitutionSigns
