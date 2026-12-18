import VerifiedTalmud.Catalog
import VerifiedTalmud.ReturnRenunciation
/-! 68a:15. Ravina’s question follows Rava’s acceptance of transfer between courtyards. Import Shmuel’s separate rule at 68b:1–2, with home rights tied to a return transfer. Even granting the first renunciation, the continuation excludes a reversal. The model requires such a reversal to restore the original right. -/
namespace Talmud.RavaCanAgreeWithShmuelInOneMatter
open Catalog

def words : List String := ["ואי", "לא", "סבר", "לה", "מר", "כשמואל"]

abbrev plan1368 (outward back home : Prop) := Talmud.ReturnRenunciation.test «shmuel-(amora)» outward back home

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["כשמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["ואי", "לא", "סבר", "לה", "מר", "כשמואל"]) ∧
    (plan1368 True False False) := by
  refine ⟨by decide, ?_⟩
  exact ⟨trivial, Or.inr ⟨rfl,id⟩, Iff.rfl⟩

theorem consequence (f r h : Prop) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 1 = ["כשמואל"]) ∧
    (plan1368 f r h → ¬h) := by
  refine ⟨by decide, ?_⟩
  unfold plan1368 Talmud.ReturnRenunciation.test
  intro hx hh
  have hr := hx.2.2.mp hh
  rcases hx.2.1 with he | he
  · exact (by decide : «shmuel-(amora)» ≠ «rav») he
  · exact he.2 hr

end Talmud.RavaCanAgreeWithShmuelInOneMatter
