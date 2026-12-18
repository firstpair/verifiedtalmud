import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 71a:5–7. The first flag marks slaughter on Shabbat, the second slaughter through an agent. The exemption modeled is the one that a capital offence would give the slaughterer himself. This follows the answer reported in Rabbi Yoḥanan’s name. The closing question about one sinning and another paying is left open in the model. -/
namespace Talmud.SlaughterThroughAnother
open Catalog

def paragraph5 : List String := ["ולא", "והתניא", "גנב", "וטבח", "בשבת", "גנב", "וטבח", "לע\"ז", "גנב", "שור", "הנסקל", "וטבחו", "משלם", "ארבעה", "וחמשה", "דברי", "ר\"מ", "וחכמים", "פוטרין"]
def paragraph6 : List String := ["אמרי", "בר", "מינה", "דההיא", "דהא", "אתמר", "עלה", "א\"ר", "יעקב", "א\"ר", "יוחנן", "ואמרי", "לה", "א\"ר", "ירמיה", "אמר", "רבי", "שמעון", "בן", "לקיש", "רבי", "אבין", "ורבי", "אלעא", "וכל", "חבורתא", "משמיה", "דרבי", "יוחנן", "אמרי", "בטובח", "ע\"י", "אחר"]
def paragraph7 : List String := ["וכי", "זה", "חוטא", "וזה", "מתחייב"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev capitalExempt (sabbath byAgent : Bool) := sabbath && !byAgent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 36).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 45).take 3 = ["משמיה", "דרבי", "יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((paragraph5.drop 16).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yaakov-bava-kamma-71a» then decide ((paragraph6.drop 8).take 1 = ["יעקב"]) else
  if p = «rabbi-yirmeyah» then decide ((paragraph6.drop 14).take 1 = ["ירמיה"]) else
  if p = «rabbi-avin-(ravin)» then decide ((paragraph6.drop 20).take 2 = ["רבי", "אבין"]) else
  if p = «rabbi-ilaa» then decide ((paragraph6.drop 22).take 2 = ["ורבי", "אלעא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «rabbi-yaakov-bava-kamma-71a» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-avin-(ravin)» = true ∧
     participant «rabbi-ilaa» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 3 = ["גנב", "וטבח", "בשבת"] ∧
     (words.drop 12).take 3 = ["משלם", "ארבעה", "וחמשה"]) ∧
    (capitalExempt s true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s a : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «rabbi-yaakov-bava-kamma-71a» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-avin-(ravin)» = true ∧
     participant «rabbi-ilaa» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 52).take 5 = ["וכי", "זה", "חוטא", "וזה", "מתחייב"]) ∧
    (capitalExempt s a = true ↔ s = true ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.SlaughterThroughAnother
