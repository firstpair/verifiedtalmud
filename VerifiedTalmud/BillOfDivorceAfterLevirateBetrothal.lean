import VerifiedTalmud.Catalog
/-! 51a:2–3. Rabban Gamliel (of Yavneh; ר"ג in the Mishnah) is unsure whether levirate betrothal acquires. The first flag says the first act works, the second that the second act works; acts of one kind share one answer, so a second act of the same kind never adds anything. Abaye cites the concession that a bill of divorce after levirate betrothal, and the reverse, are effective. Acts of different kinds can have different answers, so the second can accomplish something when the first did not. -/
namespace Talmud.BillOfDivorceAfterLevirateBetrothal
open Catalog

def paragraph2 : List String := ["מאמר", "אי", "קני", "אי", "לא", "קני", "אי", "קמא", "קני", "בתרא", "מאי", "קעביד", "ואי", "קמא", "לא", "קני", "בתרא", "נמי", "לא", "קני"]
def paragraph3 : List String := ["איתיביה", "אביי", "ומודה", "ר\"ג", "שיש", "גט", "אחר", "מאמר", "ומאמר", "אחר", "הגט", "וגט", "אחר", "ביאה", "ומאמר", "ומאמר", "אחר", "ביאה", "וגט"]

def words : List String := paragraph2 ++ paragraph3
abbrev secondAccomplishes (firstWorks secondWorks : Bool) : Bool := !firstWorks && secondWorks

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 20).take 2 = ["איתיביה", "אביי"]) else
  if p = «rabban-gamliel» then decide ((words.drop 22).take 2 = ["ומודה", "ר\"ג"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 6).take 14 = ["אי", "קמא", "קני", "בתרא", "מאי", "קעביד", "ואי", "קמא", "לא", "קני", "בתרא", "נמי", "לא", "קני"]) ∧
    (secondAccomplishes w w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 22).take 9 = ["ומודה", "ר\"ג", "שיש", "גט", "אחר", "מאמר", "ומאמר", "אחר", "הגט"]) ∧
    (secondAccomplishes false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BillOfDivorceAfterLevirateBetrothal
