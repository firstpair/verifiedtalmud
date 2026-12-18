import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 15b:9–10. Preserve the variants as a set of final lengths in cubits. Compare all with Rabbi Yirmeya’s two-cubit starting point, without assigning the anonymous versions to him. -/
namespace Talmud.EstherMeasure
open Catalog

def reported (p : Person) (n : Nat) := p = «esther» ∧ n ∈ [12,16,24,60,200]
def attribution9 : List String := ["ויהי", "כראות", "המלך", "את", "אסתר", "המלכה", "אמר", "רבי", "יוחנן", "ג'", "מלאכי", "השרת", "נזדמנו", "לה", "באותה", "שעה", "אחד", "שהגביה", "את", "צוארה", "ואחד", "שמשך", "חוט", "של", "חסד", "עליה", "ואחד", "שמתח", "את", "השרביט"]
def attribution10 : List String := ["וכמה", "אמר", "רבי", "ירמיה", "שתי", "אמות", "היה", "והעמידו", "על", "שתים", "עשרה", "ואמרי", "לה", "על", "שש", "עשרה", "ואמרי", "לה", "על", "עשרים", "וארבע", "במתניתא", "תנא", "על", "ששים", "וכן", "אתה", "מוצא", "באמתה", "של", "בת", "פרעה", "וכן", "אתה", "מוצא", "בשיני", "רשעים", "דכתיב", "(תהלים", "ג,", "ח)", "שיני", "רשעים", "שברת", "ואמר", "ריש", "לקיש", "אל", "תקרי", "שברת", "אלא", "שריבבת", "רבה", "בר", "עופרן", "אמר", "משום", "ר\"א", "ששמע", "מרבו", "ורבו", "מרבו", "מאתים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution9.drop 7).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution10.drop 2).take 2 = ["רבי", "ירמיה"]) else
  if p = «pharaohs-daughter» then decide ((attribution10.drop 30).take 2 = ["בת", "פרעה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution10.drop 45).take 2 = ["ריש", "לקיש"]) else
  if p = «rabba-bar-oferan» then decide ((attribution10.drop 52).take 3 = ["רבה", "בר", "עופרן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution10.drop 56).take 2 = ["משום", "ר\"א"]) else
  false

theorem bounds (n : Nat) (h : reported «esther» n) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «pharaohs-daughter» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabba-bar-oferan» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (10 ≤ n-2 ∧ n-2 ≤ 198) := by
  refine ⟨by decide, ?_⟩
  have := h.2; simp at this; omega
theorem large (n : Nat) (h : reported «esther» n) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «pharaohs-daughter» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabba-bar-oferan» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (60 < n ↔ n = 200) := by
  refine ⟨by decide, ?_⟩
  have := h.2; simp at this; omega
theorem factors (f : Nat) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «pharaohs-daughter» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabba-bar-oferan» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (reported «esther» (2*f) ↔ f ∈ [6,8,12,30,100]) := by
  refine ⟨by decide, ?_⟩
  simp [reported]; omega
theorem injective (m n : Nat) (x : reported «esther» m) (y : reported «esther» n) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «pharaohs-daughter» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabba-bar-oferan» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (m-2 = n-2 ↔ m = n) := by
  refine ⟨by decide, ?_⟩
  have := (bounds _ x).2; have := (bounds _ y).2; omega

end Talmud.EstherMeasure
