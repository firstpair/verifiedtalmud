import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoAnatomicalClasses
open Catalog

/- SOURCE: Chullin 45a:15.
MODELING: In the terminology transmitted from Bar Kappara model the transition at the start of extension as a cut in an ordered coordinate. Take the transition point in the second category without giving physical coordinates. -/

def cranial (p : Person) (position : Nat) (boundary : Nat) := p=«bar-kappara» ∧ position<boundary

def spinal (p : Person) (position : Nat) (boundary : Nat) := p=«bar-kappara» ∧ boundary≤position

def attribution15 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יהושע", "בן", "לוי", "כנגדו", "בביצים", "ניכר", "א\"ר", "שמעון", "בן", "פזי", "אמר", "ריב\"ל", "משום", "בר", "קפרא", "מוח", "כל", "מה", "שבקדירה", "נדון", "כמוח", "התחיל", "למשוך", "נדון", "כחוט", "השדרה", "ומהיכן", "מתחיל", "לימשך", "אמר", "רבי", "יצחק", "בר", "נחמני", "לדידי", "מיפרשא", "לי", "מיניה", "דרבי", "יהושע", "בן", "לוי", "כמין", "שני"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution15.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution15.drop 6).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((attribution15.drop 14).take 3 = ["שמעון", "בן", "פזי"]) else
  if p = «rabbi-yitzhak-b-nahmani» then decide ((attribution15.drop 37).take 4 = ["רבי", "יצחק", "בר", "נחמני"]) else
  false

theorem noBackwardSwitch (position : Nat) (boundary : Nat) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yitzhak-b-nahmani» = true) ∧
    (spinal «bar-kappara» position boundary → ∀ n : Nat, ¬cranial «bar-kappara» (position+n) boundary) := by
  refine ⟨by decide, ?_⟩
  unfold cranial spinal at *
  grind

theorem uniqueAdjacentSwitch (position : Nat) (boundary : Nat) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yitzhak-b-nahmani» = true) ∧
    (cranial «bar-kappara» position boundary ∧ spinal «bar-kappara» (position+1) boundary ↔ boundary=position+1) := by
  refine ⟨by decide, ?_⟩
  unfold cranial spinal at *
  grind

end Talmud.TwoAnatomicalClasses
