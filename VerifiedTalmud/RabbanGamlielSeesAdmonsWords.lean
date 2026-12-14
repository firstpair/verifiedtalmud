import VerifiedTalmud.Catalog
/-! 109a:11. The first flag says the ruling is Admon’s, the second that Rabban Gamliel said he sees Admon’s words. Wherever Rabban Gamliel said so, the halakha follows Admon. Rabban Gamliel is left unnamed because the catalog has several entries of that name. In his other rulings, where Rabban Gamliel did not express agreement, the halakha does not follow Admon. -/
namespace Talmud.RabbanGamlielSeesAdmonsWords
open Catalog

def words : List String := ["בכ\"מ", "שאמר", "רבן", "גמליאל", "רואה", "אני", "את", "דברי", "אדמון", "הלכה", "כמותו", "אינך", "לא:"]

abbrev followsAdmon (admonRuled gamlielAgreed : Bool) : Bool := admonRuled && gamlielAgreed

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 7).take 2 = ["דברי", "אדמון"]) else
  false

theorem textualCase  :
    (inPassage «admon» = true ∧
     (words.drop 4).take 7 = ["רואה", "אני", "את", "דברי", "אדמון", "הלכה", "כמותו"]) ∧
    (followsAdmon true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «admon» = true ∧
     (words.drop 10).take 2 = ["כמותו", "אינך"]) ∧
    (followsAdmon true false = false ∧ followsAdmon false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RabbanGamlielSeesAdmonsWords
