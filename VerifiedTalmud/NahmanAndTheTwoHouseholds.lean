import VerifiedTalmud.Catalog
/-! 80b:3. Rav Naḥman mentions a second difference between the households in the story of Rav Bivi. Code the two observations by opposite corners of a square. Two explanations, each using only one feature, fit both reports but disagree on a mixed case. An observation discriminates the two single-feature explanations exactly when the features differ. Neither the story nor this logical test establishes a causal effect. -/
namespace Talmud.NahmanAndTheTwoHouseholds
open Catalog

def words : List String := ["רב", "ביבי", "הויא", "ליה", "ברתא", "טפלה", "אבר", "אבר", "שקל", "בה", "ד'", "מאות", "זוזי", "הוה", "ההוא", "נכרי", "בשבבותיה", "הויא", "ליה", "ברתא", "טפלה", "בחד", "זימנא", "ומתה", "אמר", "קטל", "רב", "ביבי", "לברתי", "אמר", "רב", "נחמן", "רב", "ביבי", "דשתי", "שיכרא", "בעיין", "בנתיה", "טפלא", "אנן", "דלא", "שתינן", "שיכרא", "לא", "בעיין", "בנתן", "טפלא:"]

def fits (f : Bool → Bool → Bool) := f true true = true ∧ f false false = false

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 0).take 2 = ["רב", "ביבי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 30).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 2 = ["אבר", "אבר"] ∧
     (words.drop 21).take 2 = ["בחד", "זימנא"] ∧
     (words.drop 32).take 4 = ["רב", "ביבי", "דשתי", "שיכרא"] ∧
     (words.drop 39).take 4 = ["אנן", "דלא", "שתינן", "שיכרא"]) ∧
    (∃ f g, fits f ∧ fits g ∧ f true false ≠ g true false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun a _ => a, fun _ b => b, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, by decide⟩

theorem consequence (x y : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 3 = ["טפלה", "אבר", "אבר"] ∧
     (words.drop 20).take 4 = ["טפלה", "בחד", "זימנא", "ומתה"] ∧
     (words.drop 29).take 3 = ["אמר", "רב", "נחמן"]) ∧
    (((fun a _ : Bool => a) x y ≠ (fun _ b : Bool => b) x y) ↔ ¬ ((x = true ∧ y = true) ∨ (x = false ∧ y = false))) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.NahmanAndTheTwoHouseholds
