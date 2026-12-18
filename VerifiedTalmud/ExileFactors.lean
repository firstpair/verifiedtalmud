import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExileFactors
open Catalog

/- SOURCE: Sanhedrin 97b:4–7.
MODELING: Compare the English witness’s explicit expansions of two rejected interpretations in half-units. The Hebrew cites the verses without quantifying the Egyptian base. No date is forecast. -/

def scales (p : Person) (base : Nat) (first : Nat) (second : Nat) := p=«rabbi-simlai» ∧ first=7*base ∧ second=6*base

def attribution4 : List String := ["תניא", "רבי", "נתן", "אומר", "מקרא", "זה", "נוקב", "ויורד", "עד", "תהום", "(חבקוק", "ב,", "ג)", "כי", "עוד", "חזון", "למועד", "ויפח", "לקץ", "ולא", "יכזב", "אם", "יתמהמה", "חכה", "לו", "כי", "בא", "יבא", "לא", "יאחר"]
def attribution5 : List String := ["לא", "כרבותינו", "שהיו", "דורשין", "(דניאל", "ז,", "כה)", "עד", "עידן", "עידנין", "ופלג", "עידן"]
def attribution7 : List String := ["ולא", "כרבי", "עקיבא", "שהיה", "דורש", "(חגי", "ב,", "ו)", "עוד", "אחת", "מעט", "היא", "ואני", "מרעיש", "את", "השמים", "ואת", "הארץ"]

def participant (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((attribution4.drop 1).take 2 = ["רבי", "נתן"]) else
  if p = «habakkuk» then decide ((attribution4.drop 10).take 3 = ["(חבקוק", "ב,", "ג)"]) else
  if p = «daniel» then decide ((attribution5.drop 4).take 3 = ["(דניאל", "ז,", "כה)"]) else
  if p = «rabbi-akiva» then decide ((attribution7.drop 1).take 2 = ["כרבי", "עקיבא"]) else
  if p = «haggai» then decide ((attribution7.drop 5).take 3 = ["(חגי", "ב,", "ו)"]) else
  false

theorem gap (base : Nat) (first : Nat) (second : Nat) : (participant «rabbi-natan-habavli» = true ∧
     participant «habakkuk» = true ∧
     participant «daniel» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «haggai» = true) ∧
    (scales «rabbi-simlai» base first second → first-second=base) := by
  refine ⟨by decide, ?_⟩
  unfold scales at *
  grind

theorem noncoincidence (base : Nat) (first : Nat) (second : Nat) : (participant «rabbi-natan-habavli» = true ∧
     participant «habakkuk» = true ∧
     participant «daniel» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «haggai» = true) ∧
    (scales «rabbi-simlai» base first second → (first=second ↔ base=0)) := by
  refine ⟨by decide, ?_⟩
  unfold scales at *
  grind

end Talmud.ExileFactors
