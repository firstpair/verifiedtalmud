import VerifiedTalmud.Catalog
/-! 50a:15. Rabba bar bar Ḥana reports Rabbi Yoḥanan. Fix planting for animal feed and a subsequent change before detachment. Test the need to designate the endives again after detachment. Vary both acts of designation. The early-intent theory differs from Rabbi Yoḥanan’s only if a decision was made early and never renewed. -/
namespace Talmud.EndivesAndRenewedIntent
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "עולשין", "שזרען", "מתחילה", "לבהמה", "ונמלך", "עליהן", "לאדם"]
def context50bp1 : List String := ["צריכות", "מחשבה", "לכשיתלשו", "קסבר", "מחשבת", "חבור", "לא", "שמה", "מחשבה"]


def designated (attachedIntent detachedIntent acceptsEarly : Bool) :=
  detachedIntent || (attachedIntent && acceptsEarly)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["יוחנן", "עולשין"]) else
  false

theorem change (d : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context50bp1.drop 0).take 3 = ["צריכות", "מחשבה", "לכשיתלשו"] ∧
     (words.drop 8).take 6 = ["שזרען", "מתחילה", "לבהמה", "ונמלך", "עליהן", "לאדם"]) ∧
    (designated true d false = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem timing (a d : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context50bp1.drop 4).take 5 = ["מחשבת", "חבור", "לא", "שמה", "מחשבה"] ∧
     (words.drop 7).take 4 = ["עולשין", "שזרען", "מתחילה", "לבהמה"]) ∧
    (designated a d true ≠ designated a d false ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.EndivesAndRenewedIntent
