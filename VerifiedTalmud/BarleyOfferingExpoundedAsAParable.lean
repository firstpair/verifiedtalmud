import VerifiedTalmud.Catalog
/-! 15a:13. Just as her deeds were those of an animal, so her offering is animal fodder, barley. The first flag is that her deeds were an animal's; the second that Rabban Gamliel's reason is followed. He is taken to be Rabban Gamliel of Yavneh. Scribes, let me expound it as an allegory; the reason holds only on his exposition. -/
namespace Talmud.BarleyOfferingExpoundedAsAParable
open Catalog

def words : List String := ["רבן", "גמליאל", "אומר", "כשם", "כו'", "תניא", "אמר", "להן", "רבן", "גמליאל", "לחכמים", "סופרים", "הניחו", "לי", "ואדרשנה", "כמין", "חומר"]

abbrev barley (animalActs gamliel : Bool) : Bool := animalActs && gamliel

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 0).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 4 = ["רבן", "גמליאל", "אומר", "כשם"]) ∧
    (barley true true = true ∧ barley false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 12).take 5 = ["הניחו", "לי", "ואדרשנה", "כמין", "חומר"]) ∧
    (barley a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BarleyOfferingExpoundedAsAParable
