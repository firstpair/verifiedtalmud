import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 7b:16. Rav Safra’s objection quotes a reading that requires both flock and cattle. Relative to ordinary Passover eligibility the unexplained category is precisely cattle. Let a second category supplement the ordinary Passover offering. The combined coverage fits the verse precisely if that category allows cattle, even if its flock eligibility is left open. The text identifies peace offerings. -/
namespace Talmud.SafraOnTheSurplusPassoverOffering
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "ספרא", "האי", "וזבחת", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדרב", "נחמן", "דאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "מנין", "למותר", "פסח", "שקרב", "שלמים", "שנאמר", "(דברים", "טז,", "ב)", "וזבחת", "פסח", "לה'", "אלהיך", "צאן", "ובקר", "והלא", "אין", "פסח", "בא", "אלא", "מן", "הכבשים", "ומן", "העזים", "מכאן", "למותר", "הפסח", "שיהא", "לדבר", "הבא", "מן", "הצאן", "ומן", "הבקר", "ומאי", "ניהו", "שלמים"]

def canCover (flock cattle : Bool) := flock && cattle
def paschal (cattle : Bool) := !cattle

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 2 = ["רב", "נחמן"]) else
  if p = «rav-safra» then decide ((words.drop 2).take 2 = ["רב", "ספרא"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 18).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 36).take 9 = ["והלא", "אין", "פסח", "בא", "אלא", "מן", "הכבשים", "ומן", "העזים"] ∧
     (words.drop 51).take 4 = ["מן", "הצאן", "ומן", "הבקר"]) ∧
    ((canCover f c = true ∧ paschal c = false) ↔ f = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (extra : Bool → Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 45).take 13 = ["מכאן", "למותר", "הפסח", "שיהא", "לדבר", "הבא", "מן", "הצאן", "ומן", "הבקר", "ומאי", "ניהו", "שלמים"]) ∧
    ((∀ c, (paschal c || extra c) = true) ↔ extra true = true) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [paschal] using h true
  · intro h c
    cases c <;> simp [paschal,h]

end Talmud.SafraOnTheSurplusPassoverOffering
