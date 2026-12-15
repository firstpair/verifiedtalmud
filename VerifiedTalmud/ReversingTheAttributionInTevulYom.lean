import VerifiedTalmud.Catalog
/-! 128a:6. Keep Rabbi Yoshiya as reporter and Rabbi Yoḥanan as the authority whose meaning he explains. Under Rabbi Yehuda HaNasi’s premise use two Boolean rulings for the positions in the parallel mishna, without assigning their original order. -/
namespace Talmud.ReversingTheAttributionInTevulYom
open Catalog

def words : List String := ["אמר", "ר'", "יאשיה", "הכי", "אמר", "ר'", "יוחנן", "לדברי", "רבי", "מוחלפת", "השיטה"]

abbrev switch (p : Bool × Bool) := (p.2,p.1)
abbrev speakers := words.take 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 1).take 2 = ["ר'", "יאשיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabi» then decide ((words.drop 8).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 7 = ["אמר", "ר'", "יאשיה", "הכי", "אמר", "ר'", "יוחנן"]) ∧
    (speakers[2]? = some "יאשיה" ∧ speakers[6]? = some "יוחנן") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 7).take 4 = ["לדברי", "רבי", "מוחלפת", "השיטה"]) ∧
    (switch (a,b) ≠ (a,b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ReversingTheAttributionInTevulYom
