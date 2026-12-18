import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 33a:2-3. Zevid reports Rava’s version applying Yose ben Ḥanina’s monetary distinction to the later case and a fortiori to the earlier.
MODEL: Compare only monetary liability across the two readings, counting cases and leaving the four separate heads of payment unpriced.
-/
namespace Talmud.ScopeOfExemption
open Catalog

def actionable (v : Option Person) (first second : Nat) :=
  first + if v=some «rav-zevid» then second else 0

def attribution2 : List String := ["רב", "זביד", "משמיה", "דרבא", "מתני", "לה", "אהא", "ומצא", "פרט", "לממציא", "את", "עצמו", "מכאן", "א\"ר", "אליעזר", "בן", "יעקב", "מי", "שיצתה", "אבן", "מתחת", "ידו", "והוציא", "הלה", "את", "ראשו", "וקיבלה", "פטור", "א\"ר", "יוסי", "בר", "חנינא", "פטור", "מגלות", "וחייב", "בארבעה", "דברים"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution2.drop 3).take 1 = ["דרבא"]) else
  if p = «eliezer-ben-yaakov-scope-of-exemption» then decide ((attribution2.drop 14).take 3 = ["אליעזר", "בן", "יעקב"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution2.drop 29).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem same (a b : Nat) :
    (participant «rava» = true ∧
     participant «eliezer-ben-yaakov-scope-of-exemption» = true ∧
     participant «rabbi-yose-b-chanina» = true) ∧
    (actionable (some «rav-zevid») a b=actionable none a b ↔ b=0) := by
  refine ⟨by decide, ?_⟩
  simp [actionable]

theorem identify (a b c d : Nat) (h : actionable (some «rav-zevid») a b=actionable (some «rav-zevid») c d) :
    (participant «rava» = true ∧
     participant «eliezer-ben-yaakov-scope-of-exemption» = true ∧
     participant «rabbi-yose-b-chanina» = true) ∧
    (actionable none a b < actionable none c d ↔ d<b) := by
  refine ⟨by decide, ?_⟩
  simp [actionable] at *; omega

end Talmud.ScopeOfExemption
