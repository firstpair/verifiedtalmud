import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StrongerDenial
open Catalog
set_option autoImplicit false

def denial (p : Person) (d a : Prop) := p=«zeiri» ∧ d ∧ a ∨ p=«rav-assi» ∧ ¬d ∧ a

def attribution8 : List String := ["אלא", "אהא", "ראוה", "מדברת", "עם", "אחד", "ואמרו", "לה", "מה", "טיבו", "של", "איש", "זה", "איש", "פלוני", "וכהן", "הוא", "ר\"ג", "ור\"א", "אומרים", "נאמנת", "רבי", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין", "התם", "מאי", "מגו", "איכא", "הניחא", "לזעירי", "דאמר", "מאי", "מדברת", "נסתרה", "מגו", "דאי", "בעיא", "אמרה", "לא", "נבעלתי", "וקאמרה", "נבעלתי", "מהימנא", "אלא", "לרב", "אסי", "דאמר", "מאי", "מדברת", "נבעלת", "מאי", "מגו", "איכא"]

def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((attribution8.drop 17).take 1 = ["ר\"ג"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution8.drop 18).take 1 = ["ור\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution8.drop 21).take 2 = ["רבי", "יהושע"]) else
  false

theorem gap (d a : Prop) (h : denial «zeiri» d a) : (participant «rabban-gamliel» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (d ∧ a ∧ ¬denial «rav-assi» d a) := by
  refine ⟨by decide, ?_⟩
  have distinct : «zeiri» ≠ «rav-assi» := by decide
  unfold denial at *
  grind

theorem evidence (d a : Prop) (x : denial «zeiri» d a ∨ denial «rav-assi» d a) : (participant «rabban-gamliel» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    ((denial «zeiri» d a ↔ d) ∧ (denial «rav-assi» d a ↔ ¬d)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «zeiri» ≠ «rav-assi» := by decide
  unfold denial at *
  grind

end Talmud.StrongerDenial
