import VerifiedTalmud.Catalog
/-! 57a:8–9. As 57a:6–7 and the aligned explanation specify, absent Rabbi Abbahu’s report of agreement, Rabbi Yohanan and Rabbi Yehoshua ben Levi would differ in reasoning and Rav Dimi and Ravin could agree. Restrict the model to Rav Pappa’s two reconstructions. The explicit testimony to agreement rules out his preferred reading. -/
namespace Talmud.RavPappasPreferenceBetweenTwoKindsOfDisagreement
open Catalog

def paragraph8 : List String := ["מאי", "קמ\"ל"]
def paragraph9 : List String := ["הא", "קמ\"ל", "דפליגי", "תרי", "אמוראי", "אטעמא", "דנפשייהו", "ולא", "פליגי", "תרי", "אמוראי", "אליבא", "דחד", "אמורא:"]

def words : List String := paragraph8 ++ paragraph9
abbrev reasoning1575 (explicitAgreement : Bool) := !explicitAgreement
abbrev transmission1575 (explicitAgreement : Bool) := !reasoning1575 explicitAgreement
def inPassage (p : Person) : Bool := [«rav-pappa»,«rabbi-abahu»,«rabbi-yochanan-b-napacha»,«rabbi-yehoshua-b-levi»,«rav-dimi»,«ravin»].contains p

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 0).take 2 = ["מאי", "קמ\"ל"] ∧
     (words.drop 2).take 7 = ["הא", "קמ\"ל", "דפליגי", "תרי", "אמוראי", "אטעמא", "דנפשייהו"]) ∧
    (reasoning1575 a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 9).take 7 = ["ולא", "פליגי", "תרי", "אמוראי", "אליבא", "דחד", "אמורא:"]) ∧
    (transmission1575 a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavPappasPreferenceBetweenTwoKindsOfDisagreement
