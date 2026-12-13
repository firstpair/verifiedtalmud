import VerifiedTalmud.Catalog
import VerifiedTalmud.SafraOnTheSurplusPassoverOffering
/-! 83b:1. Rav Naḥman reports the teaching of Rabba bar Avuh. The shared twenty-one words and the earlier coverage argument show why the additional category must supply the cattle case. Of extensions that cover the missing cattle case, requiring the additional offering itself to admit both flock and herd eliminates exactly those that exclude the flock. -/
namespace Talmud.NahmanAndTheSurplusInMenachot
open Catalog

def words : List String := ["מאי", "עביד", "ליה", "מבעי", "ליה", "לכדרב", "נחמן", "דאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "מנין", "למותר", "הפסח", "שקרב", "שלמים", "שנאמר", "(דברים", "טז,", "ב)", "וזבחת", "פסח", "לה'", "אלהיך", "צאן", "ובקר", "והלא", "אין", "פסח", "בא", "אלא", "מן", "הכבשים", "ומן", "העזים", "אלא", "מותר", "הפסח", "יהא", "לדבר", "הבא", "מן", "הצאן", "ומן", "הבקר"]

open SafraOnTheSurplusPassoverOffering

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 11).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (extra : Bool → Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 14).take 5 = ["מנין", "למותר", "הפסח", "שקרב", "שלמים"] ∧
     (words.drop 27).take 11 = ["צאן", "ובקר", "והלא", "אין", "פסח", "בא", "אלא", "מן", "הכבשים", "ומן", "העזים"]) ∧
    ((Talmud.NahmanAndTheSurplusInMenachot.words.drop 17).take 21 = (SafraOnTheSurplusPassoverOffering.words.drop 24).take 21 ∧ ((∀ c, (paschal c || extra c) = true) ↔ extra true = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(SafraOnTheSurplusPassoverOffering.consequence extra).2⟩

theorem consequence (extra : Bool → Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 39).take 9 = ["מותר", "הפסח", "יהא", "לדבר", "הבא", "מן", "הצאן", "ומן", "הבקר"]) ∧
    ((∀ c, (paschal c || extra c) = true) → (canCover (extra false) (extra true) = false ↔ extra false = false)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have h1 := (SafraOnTheSurplusPassoverOffering.consequence extra).2.mp h
  simp [canCover,h1]

end Talmud.NahmanAndTheSurplusInMenachot
