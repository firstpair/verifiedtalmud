import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SplitSeven
open Catalog

/- SOURCE: Yoma 70b:5.
MODELING: Compare Yehuda and Elazar son of Shimon as two transmitters. Keep the unnamed antecedent of in his name out of the formalization. -/

def early (p : Person) (morning : Nat) (evening : Nat) := p=«rabbi-elazar-b-shimon» ∧ morning=6 ∧ evening=1

def late (p : Person) (morning : Nat) (evening : Nat) := p=«rabbi-yehudah-b-ilai» ∧ morning=1 ∧ evening=6

def attribution5 : List String := ["רבי", "יהודה", "אומר", "משמו", "אחד", "קרב", "עם", "תמיד", "של", "שחר", "וששה", "עם", "תמיד", "של", "בין", "הערבים", "רבי", "אלעזר", "בר'", "שמעון", "אומר", "משמו", "ששה", "קרבין", "עם", "תמיד", "של", "שחר", "ואחד", "עם", "תמיד", "של", "בין", "הערבים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution5.drop 2).take 3 = ["אומר", "משמו", "אחד"]) else
  if p = «shimon-bar-yochai» then decide ((attribution5.drop 18).take 2 = ["בר'", "שמעון"]) else
  false

theorem invariantDailyCount (morning : Nat) (evening : Nat) : (participant «rabbi-akiva» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((early «rabbi-elazar-b-shimon» morning evening ∨ late «rabbi-yehudah-b-ilai» morning evening) → morning+evening=7 ∧ 0<morning ∧ 0<evening) := by
  refine ⟨by decide, ?_⟩
  unfold early late at *
  grind

theorem recoveringTheReport (morning : Nat) (evening : Nat) : (participant «rabbi-akiva» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((early «rabbi-elazar-b-shimon» morning evening ∨ late «rabbi-yehudah-b-ilai» morning evening) → (evening<morning ↔ early «rabbi-elazar-b-shimon» morning evening ∧ morning=evening+5)) := by
  refine ⟨by decide, ?_⟩
  unfold early late at *
  grind

end Talmud.SplitSeven
