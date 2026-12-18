import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CrownSpace
open Catalog

/- SOURCE: Avodah Zarah 44a:16.
MODELING: Samuel bar Isaac invokes capacity for two tefillin. Test that reply with additive footprints. Space for two is sufficient if the crown occupies no more than one. -/

def room (p : Person) (available : Nat) (tefillin : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ 2*tefillin≤available

def attribution16 : List String := ["(תהלים", "קיט,", "נו)", "זאת", "היתה", "לי", "כי", "פקודיך", "נצרתי", "מאי", "קאמר", "הכי", "קאמר", "בשכר", "שפקודיך", "נצרתי", "זאת", "היתה", "לי", "לעדות", "מאי", "עדותה", "א\"ר", "יהושע", "בן", "לוי", "שהיה", "מניחה", "במקום", "תפילין", "והולמתו", "והא", "בעי", "אנוחי", "תפילין", "א\"ר", "שמואל", "בר", "רב", "יצחק", "מקום", "יש", "בראש", "שראוי", "להניח", "בו", "שתי", "תפילין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution16.drop 23).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem fitCondition (available : Nat) (tefillin : Nat) (crown : Nat) : (participant «rabbi-yehoshua-b-levi» = true) ∧
    (room «rabbi-shmuel-b-yitzhak» available tefillin → crown≤tefillin → tefillin+crown≤available) := by
  refine ⟨by decide, ?_⟩
  unfold room at *
  grind

theorem tightCapacity (tefillin : Nat) (crown : Nat) : (participant «rabbi-yehoshua-b-levi» = true) ∧
    (room «rabbi-shmuel-b-yitzhak» (2*tefillin) tefillin → (tefillin+crown≤2*tefillin ↔ crown≤tefillin)) := by
  refine ⟨by decide, ?_⟩
  unfold room at *
  grind

end Talmud.CrownSpace
