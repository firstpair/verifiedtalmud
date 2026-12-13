import VerifiedTalmud.Catalog
/-! 6a:11. In Rav’s attribution to Rabbi Meir, changing the number of deaths outside the court cannot affect the intactness of the offering body. A further loss within the court changes the intactness test exactly when all judges were still alive. -/
namespace Talmud.SurvivalOfTheOfferingCourt
open Catalog

def words : List String := ["ת\"ר", "מת", "אחד", "מן", "הצבור", "חייבין", "אחד", "מבית", "דין", "פטורין", "מאן", "תנא", "אמר", "רב", "חסדא", "אמר", "רבי", "זירא", "אמר", "רב", "ירמיה", "אמר", "רב", "רבי", "מאיר", "היא", "דאמר", "ב\"ד", "מביאים", "ולא", "צבור", "הלכך", "מת", "אחד", "מן", "הצבור", "חייבין", "דהא", "קאים", "כוליה", "בית", "דין", "מת", "אחד", "מבית", "דין", "פטורין", "דהויא", "לה", "חטאת", "שמת", "אחד", "מן", "השותפין", "ומשום", "הכי", "פטורין"]

def remainsDue (courtLoss _publicLoss : Nat) := courtLoss = 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["רבי", "מאיר"]) else
  if p = «rav» then decide ((words.drop 13).take 1 = ["רב"]) else
  if p = «rav-zera» then decide ((words.drop 16).take 2 = ["רבי", "זירא"]) else
  if p = «rav-chisda» then decide ((words.drop 13).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (c p q : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 23).take 8 = ["רבי", "מאיר", "היא", "דאמר", "ב\"ד", "מביאים", "ולא", "צבור"] ∧
     (words.drop 32).take 10 = ["מת", "אחד", "מן", "הצבור", "חייבין", "דהא", "קאים", "כוליה", "בית", "דין"]) ∧
    (remainsDue c p ↔ remainsDue c q) := by
  refine ⟨by decide, ?_⟩
  unfold remainsDue
  omega

theorem consequence (c p : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 42).take 12 = ["מת", "אחד", "מבית", "דין", "פטורין", "דהויא", "לה", "חטאת", "שמת", "אחד", "מן", "השותפין"]) ∧
    ((remainsDue c p ∧ ¬ remainsDue (c+1) p) ↔ c = 0) := by
  refine ⟨by decide, ?_⟩
  unfold remainsDue
  omega

end Talmud.SurvivalOfTheOfferingCourt
