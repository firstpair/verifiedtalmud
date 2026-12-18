import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AlmondVersions
open Catalog

/- SOURCE: Chullin 25b:6–8.
MODELING: Count only bitter almonds. Compare the size distinction with the two reports from Ishmael son of Yose about his father’s view. Do not conflate the rival reports. -/

def graded (small : Nat) (due : Nat) := due=small

def exemption (p : Person) (due : Nat) := p=«rabbi-yishmael-b-yose» ∧ due=0

def inclusive (p : Person) (small : Nat) (large : Nat) (due : Nat) := p=«rabbi-yishmael-b-yose» ∧ due=small+large

def attribution7 : List String := ["רבי", "ישמעאל", "בר'", "יוסי", "אומר", "משום", "אביו", "זה", "וזה", "לפטור", "ואמרי", "לה", "זה", "וזה", "לחיוב", "אמר", "רבי", "אלעא", "הורה", "רבי", "חנינא", "בצפורי", "כדברי", "האומר", "זה", "וזה", "לפטור"]
def attribution8 : List String := ["ולמאן", "דאמר", "זה", "וזה", "לחיוב", "גדולים", "למאי", "חזו", "א\"ר", "יוחנן", "הואיל", "ויכול", "למתקן", "ע\"י", "האור:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((attribution7.drop 0).take 4 = ["רבי", "ישמעאל", "בר'", "יוסי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution7.drop 5).take 2 = ["משום", "אביו"]) else
  if p = «rabbi-ilaa» then decide ((attribution7.drop 16).take 2 = ["רבי", "אלעא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution7.drop 19).take 2 = ["רבי", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution8.drop 8).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem agreementSets (small : Nat) (large : Nat) (due : Nat) : (participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-ilaa» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (graded small due → (exemption «rabbi-yishmael-b-yose» due ↔ small=0) ∧ (inclusive «rabbi-yishmael-b-yose» small large due ↔ large=0)) := by
  refine ⟨by decide, ?_⟩
  unfold graded exemption inclusive at *
  grind

theorem relativeDeviation (small : Nat) (large : Nat) (due : Nat) : (participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-ilaa» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (graded small due → (due<small+large-due ↔ small<large)) := by
  refine ⟨by decide, ?_⟩
  unfold graded at *
  grind

end Talmud.AlmondVersions
