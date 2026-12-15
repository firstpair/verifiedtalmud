import VerifiedTalmud.Catalog
/-! 24b:18–20. Rami bar Ḥama says his winnings are an asmakhta, which does not transfer ownership, so he holds stolen money whatever other trade he has. The first flag marks Rav Sheshet’s reason, the second another trade. Rav Sheshet says it is because such people do not engage in settling the world; the difference is one who has learned another trade (24b:20), who is then fit. -/
namespace Talmud.DicePlayerAsmakhtaOrSettlement
open Catalog

def paragraph18 : List String := ["גמ׳", "משחק", "בקוביא", "מאי", "קא", "עביד", "אמר", "רמי", "בר", "חמא", "משום", "דהוה", "אסמכתא", "ואסמכתא", "לא", "קניא"]
def paragraph19 : List String := ["רב", "ששת", "אמר", "כל", "כי", "האי", "גוונא", "לאו", "אסמכתא", "היא", "אלא", "לפי", "שאין", "עסוקין", "ביישובו", "של", "עולם"]
def paragraph20 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דגמר", "אומנותא", "אחריתי"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev disqualified (sheshetView hasTrade : Bool) : Bool := !(sheshetView && hasTrade)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 7).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-sheshet» then decide ((words.drop 16).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 10).take 6 = ["משום", "דהוה", "אסמכתא", "ואסמכתא", "לא", "קניא"]) ∧
    (disqualified false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 27).take 6 = ["לפי", "שאין", "עסוקין", "ביישובו", "של", "עולם"]) ∧
    (disqualified true true = false ∧ disqualified true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DicePlayerAsmakhtaOrSettlement
