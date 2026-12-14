import VerifiedTalmud.Catalog
/-! 30a:10. Record the attribution in this first version. The flags record independent grounds of suspicion for each matter. In this version the Sages let the first imply the second. -/
namespace Talmud.SuspectedOfSabbatical
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "זו", "דברי", "ר'", "עקיבא", "סתימתאה", "אבל", "חכמים", "אומרים", "חשוד", "על", "השביעית", "חשוד", "על", "המעשר"]

abbrev source (p : Person) : Option Person := if p = «rabbah-bar-bar-chanah» then some «rabbi-yochanan-b-napacha» else none
abbrev sagesSuspectTithe (sabbatical tithe : Bool) := sabbatical || tithe

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-akiva» then decide ((words.drop 11).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן"]) ∧
    (source «rabbah-bar-bar-chanah» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 6 = ["חשוד", "על", "השביעית", "חשוד", "על", "המעשר"]) ∧
    (sagesSuspectTithe true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SuspectedOfSabbatical
