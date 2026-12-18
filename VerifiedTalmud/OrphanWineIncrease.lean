import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 52a:19. APPLICATION Wine taken without payment at four rises to six. Model the orphan’s protected interest under the cited rule. -/
namespace Talmud.OrphanWineIncrease
open Catalog

def price (p : Person) (paid : Bool) (n : Nat) :=
  if p = «shmuel-(amora)» ∧ paid = false then 6*n else 4*n

def attribution19 : List String := ["חמריה", "דרבנא", "עוקבא", "יתמא", "משכוה", "בארבעה", "ארבעה", "ואייקר", "וקם", "בשיתא", "שיתא", "אתו", "לקמיה", "דרב", "נחמן", "אמר", "להו", "היינו", "דרב", "חנילאי", "בר", "אידי", "דאמר", "רב", "חנילאי", "בר", "אידי", "אמר", "שמואל", "נכסי", "יתומין", "הרי", "הן", "כהקדש", "ולא", "מקני", "אלא", "בכספא:"]

def participant (p : Person) : Bool :=
  if p = «rabbana-ukva-orphan» then decide ((attribution19.drop 1).take 3 = ["דרבנא", "עוקבא", "יתמא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution19.drop 13).take 2 = ["דרב", "נחמן"]) else
  if p = «rav-hanilai-b-idi» then decide ((attribution19.drop 18).take 4 = ["דרב", "חנילאי", "בר", "אידי"]) else
  false

theorem difference (n : Nat) : (participant «rabbana-ukva-orphan» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-hanilai-b-idi» = true) ∧
    (price «shmuel-(amora)» false n - price «shmuel-(amora)» true n = 2*n) := by
  refine ⟨by decide, ?_⟩
  simp [price]; omega

theorem recover (n m : Nat) : (participant «rabbana-ukva-orphan» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-hanilai-b-idi» = true) ∧
    (price «shmuel-(amora)» false n = price «shmuel-(amora)» true m ↔ 3*n = 2*m) := by
  refine ⟨by decide, ?_⟩
  simp [price]; omega

end Talmud.OrphanWineIncrease
