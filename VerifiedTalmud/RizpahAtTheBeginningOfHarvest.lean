import VerifiedTalmud.Catalog
/-! 35a:1. The first coordinate identifies Rizpah daughter of Aiah. The list preserves the order of the two actions. The final flag marks the beginning of harvest. The Hebrew excerpt ends there, so the model supplies no end date. -/
namespace Talmud.RizpahAtTheBeginningOfHarvest
open Catalog

def words : List String := ["וכתיב", "(שמואל", "ב", "כא,", "י)", "ותקח", "רצפה", "בת", "איה", "את", "השק", "ותטהו", "לה", "אל", "הצור", "בתחלת", "קציר"]

inductive Action where | takeCloth | spreadOnRock deriving DecidableEq
abbrev recordOfActs := [Action.takeCloth, Action.spreadOnRock]
abbrev account := («rizpah-the-daughter-of-aiyah», recordOfActs, true)

def inPassage (p : Person) : Bool :=
  if p = «rizpah-the-daughter-of-aiyah» then decide ((words.drop 6).take 3 = ["רצפה", "בת", "איה"]) else
  false

theorem textualCase  :
    (inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     (words.drop 5).take 6 = ["ותקח", "רצפה", "בת", "איה", "את", "השק"]) ∧
    (account.1 = «rizpah-the-daughter-of-aiyah» ∧ account.2.1.head? = some .takeCloth) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     (words.drop 11).take 6 = ["ותטהו", "לה", "אל", "הצור", "בתחלת", "קציר"]) ∧
    (account.2.1.drop 1 = [.spreadOnRock] ∧ account.2.2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RizpahAtTheBeginningOfHarvest
