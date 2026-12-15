import VerifiedTalmud.Catalog
/-! 90a:3–4. Abaye explains Rabbi (Yehuda HaNasi): a person certainly reserves rights in the money; flags: the item is the Paschal lamb, it is money. Abaye would not assign it to Rabbi, since in the Paschal lamb itself a person reserves nothing; the lamb and the money are treated differently. -/
namespace Talmud.MoneyReservedButNotTheLamb
open Catalog

def paragraph3 : List String := ["והא", "רבי", "היא", "ומשום", "הכי", "מעות", "שבידו", "חולין", "(דבפסח", "לא", "משייר", "איניש)", "ובמעות", "ודאי", "משייר", "איניש"]
def paragraph4 : List String := ["וההיא", "דקא", "מוקי", "לה", "רבי", "אושעיא", "כרבי", "לא", "מוקמינא", "ליה", "אנא", "כרבי", "דבפסח", "לא", "משייר", "איניש", "(ובמעות", "משייר", "איניש", "דמעיקרא", "כי", "מפריש", "להו", "אדעתא", "דהכי", "מפריש", "להו"]

def words : List String := paragraph3 ++ paragraph4
abbrev ownerKeeps (paschal money : Bool) : Bool := money && !paschal

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 20).take 2 = ["רבי", "אושעיא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 12).take 4 = ["ובמעות", "ודאי", "משייר", "איניש"]) ∧
    (ownerKeeps false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 17).take 6 = ["דקא", "מוקי", "לה", "רבי", "אושעיא", "כרבי"]) ∧
    (ownerKeeps true true = false ∧ ownerKeeps false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoneyReservedButNotTheLamb
