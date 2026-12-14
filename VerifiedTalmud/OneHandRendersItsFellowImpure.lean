import VerifiedTalmud.Catalog
/-! 24a:9–10. Only then is it noteworthy that a dry hand defiles its fellow. The first flag says the hand is dry, the second that it is not in contact. They taught that one hand renders the other impure only if it is his own hand; another person’s hand is not affected. -/
namespace Talmud.OneHandRendersItsFellowImpure
open Catalog

def paragraph9 : List String := ["אי", "אמרת", "בשלמא", "שלא", "בחיבורין", "היינו", "רבותיה", "דנגובה", "אלא", "אי", "אמרת", "בחיבורין", "אין", "שלא", "בחיבורין", "לא", "מאי", "רבותא", "דנגובה"]
def paragraph10 : List String := ["איתמר", "נמי", "אמר", "ריש", "לקיש", "לא", "שנו", "אלא", "ידו"]

def words : List String := paragraph9 ++ paragraph10
abbrev noteworthy (dryHand notInContact : Bool) : Bool := dryHand && notInContact
abbrev rendersImpure (ownHand inContact : Bool) : Bool := ownHand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 21).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 5 = ["שלא", "בחיבורין", "היינו", "רבותיה", "דנגובה"]) ∧
    (noteworthy true true = true ∧ noteworthy d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 4 = ["לא", "שנו", "אלא", "ידו"]) ∧
    (rendersImpure true c = true ∧ rendersImpure false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OneHandRendersItsFellowImpure
