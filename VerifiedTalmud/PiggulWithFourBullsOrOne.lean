import VerifiedTalmud.Catalog
/-! 42b:4–5. Count bulls and goats: Rabbah takes four of each, so that the improper intent falls in a rite already completed with other animals. Rava: even one bull and one goat, since the offering is accepted for its piggul. -/
namespace Talmud.PiggulWithFourBullsOrOne
open Catalog

def paragraph4 : List String := ["אמר", "רבה", "משכחת", "לה", "בארבעה", "פרים", "ובד'", "שעירים"]
def paragraph5 : List String := ["רבא", "אמר", "אפילו", "תימא", "בפר", "אחד", "ושעיר", "אחד", "לפיגולו", "מרצה"]

def words : List String := paragraph4 ++ paragraph5
abbrev animalsNeeded (bulls goats : Nat) : Nat := bulls + goats

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "משכחת"]) else
  if p = «rava» then decide ((words.drop 8).take 3 = ["רבא", "אמר", "אפילו"]) else
  false

theorem textualCase (b g : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אמר", "רבה", "משכחת", "לה", "בארבעה", "פרים"]) ∧
    (b = 4 → g = 4 → animalsNeeded b g = 8) := by
  refine ⟨by decide, ?_⟩
  unfold animalsNeeded
  omega

theorem consequence (b g : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 8 = ["רבא", "אמר", "אפילו", "תימא", "בפר", "אחד", "ושעיר", "אחד"]) ∧
    (b = 1 → g = 1 → animalsNeeded b g = 2) := by
  refine ⟨by decide, ?_⟩
  unfold animalsNeeded
  omega

end Talmud.PiggulWithFourBullsOrOne
