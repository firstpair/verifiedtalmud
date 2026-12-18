import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 46a:5–6. The flag says the view is Rabbi Yannai’s; level 0 is between the wings and level 1 below them. A cut within the cord makes the bird a tereifa: for Rabbi Yannai down to below the wings, for Reish Lakish (ר״ל) only to between them. The first flag says checking between the wings was enough, the second that the house of the Nasi summoned the examiner. Ben Pazi left after checking between the wings, but he was summoned, so his leaving is explained either way. -/
namespace Talmud.SpinalCordOfABird
open Catalog

def paragraph5 : List String := ["בעופא", "ר'", "ינאי", "אומר", "למטה", "מן", "האגפים", "ור\"ל", "אמר", "עד", "בין", "אגפים"]
def paragraph6 : List String := ["אמר", "עולא", "הוה", "קאימנא", "קמיה", "דבן", "פזי", "ואייתו", "לקמיה", "עופא", "ובדק", "עד", "בין", "אגפים", "ושלח", "ליה", "דבי", "נשיאה", "וקם", "ואזל", "ולא", "ידענא", "אי", "משום", "דלא", "צריך", "למבדק", "טפי", "אי", "משום", "כבוד", "נשיאה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev treifa (yannai : Bool) (level : Nat) : Bool := decide (level ≤ (if yannai then 1 else 0))
abbrev leftWhy (sufficient summoned : Bool) : Bool := sufficient || summoned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 1 = ["ינאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 1 = ["ור\"ל"]) else
  if p = «ulla» then decide ((words.drop 13).take 1 = ["עולא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((paragraph6.drop 5).take 2 = ["דבן", "פזי"]) else
  false

theorem textualCase (y : Bool) :
    (participant «rabbi-shimon-b-pazzi» = true) ∧
    ((inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 1).take 6 = ["ר'", "ינאי", "אומר", "למטה", "מן", "האגפים"]) ∧
    (treifa y 0 = true ∧ treifa true 1 = true ∧ treifa false 1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s : Bool) :
    (participant «rabbi-shimon-b-pazzi» = true) ∧
    ((inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 32).take 8 = ["ולא", "ידענא", "אי", "משום", "דלא", "צריך", "למבדק", "טפי"]) ∧
    (leftWhy s true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SpinalCordOfABird
