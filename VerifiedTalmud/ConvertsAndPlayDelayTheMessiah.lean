import VerifiedTalmud.Catalog
/-! 13b:5–6. The flags say whether the person is a convert and whether he plays with children; either delays. No: those are liable to stoning, a graver matter than delay. -/
namespace Talmud.ConvertsAndPlayDelayTheMessiah
open Catalog

def paragraph5 : List String := ["ת\"ר", "הגרים", "והמשחקין", "בתינוקות", "מעכבין", "את", "המשיח", "בשלמא", "גרים", "כדר'", "חלבו", "דא\"ר", "חלבו", "קשין", "גרים", "לישראל", "כספחת", "אלא", "משחקין", "בתנוקות", "מאי", "היא"]
def paragraph6 : List String := ["אילימא", "משכב", "זכור", "בני", "סקילה", "נינהו", "אלא", "דרך", "אברים", "בני", "מבול", "נינהו"]

def words : List String := paragraph5 ++ paragraph6
abbrev delays2448 (convert play : Bool) : Bool := convert || play

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 9).take 2 = ["כדר'", "חלבו"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 1).take 6 = ["הגרים", "והמשחקין", "בתינוקות", "מעכבין", "את", "המשיח"]) ∧
    (delays2448 c p = true ↔ c = true ∨ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 22).take 6 = ["אילימא", "משכב", "זכור", "בני", "סקילה", "נינהו"]) ∧
    (delays2448 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertsAndPlayDelayTheMessiah
