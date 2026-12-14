import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22a:11. The Gemara answers its question with Yoḥani bat Retivi. Following the usual explanation that she used prayer as a cover for sorcery, the second flag marks such prayer and the first a maiden. On this reading the baraita speaks only of a case like Yoḥani’s, so prayer that covers no sorcery is excluded. -/
namespace Talmud.PrayingMaidenLikeYohani
open Catalog

def words : List String := ["כי", "קאמר", "כגון", "יוחני", "בת", "רטיבי"]

abbrev erodesWorld (maiden prayerCoversSorcery : Bool) := maiden && prayerCoversSorcery

def inPassage (p : Person) : Bool :=
  if p = «yohani-bat-retivi» then decide ((words.drop 3).take 3 = ["יוחני", "בת", "רטיבי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «yohani-bat-retivi» = true ∧
     (words.drop 2).take 4 = ["כגון", "יוחני", "בת", "רטיבי"]) ∧
    (erodesWorld m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «yohani-bat-retivi» = true ∧
     (words.drop 0).take 2 = ["כי", "קאמר"]) ∧
    (erodesWorld m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PrayingMaidenLikeYohani
