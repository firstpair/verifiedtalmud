import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 38a:16–17. Signs are ranked by strength: spurting 1, convulsion of foreleg or hind leg 2, both legs as Rabban Gamliel requires 3. The Rabbis’ word “until” answers Rabbi Eliezer, so spurting falls short of their requirement of 2. The flags record whether the animal convulsed and whether it did so at the end of the slaughter. Rava places the convulsion the Rabbis spoke of at the end of the act. -/
namespace Talmud.ConvulsionAtTheEnd
open Catalog

def paragraph16 : List String := ["אלא", "פשיטא", "אדר\"א", "ואי", "עדיף", "מאי", "עד"]
def paragraph17 : List String := ["רבא", "אמר", "פירכוס", "שאמרו", "בסוף", "שחיטה", "אמר", "רבא", "מנא", "אמינא", "לה", "דתניא", "שור"]

def words : List String := paragraph16 ++ paragraph17
abbrev signSuffices (sign required : Nat) : Bool := decide (required ≤ sign)
abbrev validByConvulsion (convulsed atEnd : Bool) := convulsed && atEnd

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 2 = ["רבא", "אמר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((paragraph16.drop 2).take 1 = ["אדר\"א"]) else
  false

theorem textualCase  :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["ואי", "עדיף", "מאי", "עד"]) ∧
    (signSuffices 1 2 = false ∧ signSuffices 2 2 = true ∧ signSuffices 3 2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c e : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["פירכוס", "שאמרו", "בסוף", "שחיטה"]) ∧
    (validByConvulsion c e = true ↔ c = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.ConvulsionAtTheEnd
