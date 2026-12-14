import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 39b:11. The first flag marks a rapist rather than a seducer, the second that the woman wants the marriage. A rapist “drinks from his vessel”: he must marry her if she wishes. Since the laws of the rapist and the seducer are learned from each other, why is the seducer not also compelled? On the mishna the seducer is not compelled, whatever the woman wants. -/
namespace Talmud.RapistAndSeducerLearnFromEachOther
open Catalog

def words : List String := ["אונס", "שותה", "בעציצו:", "אמר", "ליה", "רבא", "מפרזקיא", "לרב", "אשי", "מכדי", "מיגמר", "גמרי", "מהדדי"]

abbrev mustMarry (rapist womanWilling : Bool) : Bool := rapist && womanWilling

def inPassage (p : Person) : Bool :=
  if p = «rava-of-parzakya» then decide ((words.drop 5).take 2 = ["רבא", "מפרזקיא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava-of-parzakya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 2 = ["אונס", "שותה"]) ∧
    (mustMarry true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava-of-parzakya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 4 = ["מכדי", "מיגמר", "גמרי", "מהדדי"]) ∧
    (mustMarry false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RapistAndSeducerLearnFromEachOther
