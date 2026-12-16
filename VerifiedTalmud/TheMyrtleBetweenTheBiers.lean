import VerifiedTalmud.Catalog
/-! 37a:1. Sheila fears an adverse report to Rav. His request precedes his death and the later observation of the myrtle. The inference follows the sight of the myrtle moving between the biers. The chronology concerns the report, leaving the actual time of reconciliation unspecified. -/
namespace Talmud.TheMyrtleBetweenTheBiers
open Catalog

def words : List String := ["אזל", "שילא", "אמר", "לדביתהו", "צבית", "לי", "זוודתא", "דלא", "ליזיל", "ולימא", "ליה", "לרב", "מילי", "עילואי", "צביתה", "ליה", "זוודתא", "נח", "נפשיה", "דשילא", "חזו", "דפרחא", "אסא", "מהאי", "פוריא", "להאי", "פוריא", "אמרי", "ש\"מ", "עבדו", "רבנן", "פייסא"]

abbrev sequence267 (request death sign inference : Nat) := request < death ∧ death < sign ∧ sign < inference

def inPassage (p : Person) : Bool :=
  if p = «sheila-b-avina» then decide ((words.drop 1).take 1 = ["שילא"]) else
  if p = «rav» then decide ((words.drop 11).take 1 = ["לרב"]) else
  false

theorem textualCase (r d s i : Nat) :
    (inPassage «sheila-b-avina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["אזל", "שילא", "אמר", "לדביתהו", "צבית", "לי", "זוודתא"] ∧
     (words.drop 7).take 7 = ["דלא", "ליזיל", "ולימא", "ליה", "לרב", "מילי", "עילואי"] ∧
     (words.drop 17).take 3 = ["נח", "נפשיה", "דשילא"]) ∧
    (sequence267 r d s i → r < s) := by
  refine ⟨by decide, ?_⟩
  unfold sequence267
  omega

theorem consequence (r d s i : Nat) :
    (inPassage «sheila-b-avina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 7 = ["חזו", "דפרחא", "אסא", "מהאי", "פוריא", "להאי", "פוריא"] ∧
     (words.drop 27).take 5 = ["אמרי", "ש\"מ", "עבדו", "רבנן", "פייסא"]) ∧
    (sequence267 r d s i → d < i ∧ s < i) := by
  refine ⟨by decide, ?_⟩
  unfold sequence267
  omega

end Talmud.TheMyrtleBetweenTheBiers
