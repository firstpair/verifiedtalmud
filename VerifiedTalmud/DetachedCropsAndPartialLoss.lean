import VerifiedTalmud.Catalog
/-! 12b:4. In the position transmitted by Rabban Shimon ben Gamliel in Rabbi Yose’s name, a partial loss can justify work for detached produce even while total loss fails to justify it for an attached crop. This requires at least two units. No test of the quantity lost alone matches that quoted distinction for every crop. The opening speaker declines to follow the individual view. -/
namespace Talmud.DetachedCropsAndPartialLoss
open Catalog

def words : List String := ["אמר", "ליה", "יחידאה", "היא", "ולא", "סבירא", "לן", "כוותיה", "דתניא", "כלל", "אמר", "רבן", "שמעון", "בן", "גמליאל", "משום", "ר'", "יוסי", "דבר", "התלוש", "מן", "הקרקע", "אפילו", "מקצתו", "אבוד", "מותר", "והמחובר", "לקרקע", "אפי'", "כולו", "אבוד", "אסור"]

def allowed (detached : Bool) (loss total : Nat) := detached = true ∧ 0 < loss ∧ loss ≤ total

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 1 = ["יוסי"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 14 = ["דבר", "התלוש", "מן", "הקרקע", "אפילו", "מקצתו", "אבוד", "מותר", "והמחובר", "לקרקע", "אפי'", "כולו", "אבוד", "אסור"]) ∧
    ((∃ n, n < t ∧ allowed true n t ∧ ¬ allowed false t t) ↔ 2 ≤ t) := by
  refine ⟨by decide, ?_⟩
  simp only [allowed]
  constructor
  · rintro ⟨n,h,⟨_,p,_⟩,_⟩
    omega
  · intro h
    exact ⟨1,by omega,⟨trivial,by omega,by omega⟩,by simp⟩

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 6 = ["יחידאה", "היא", "ולא", "סבירא", "לן", "כוותיה"] ∧
     (words.drop 22).take 4 = ["אפילו", "מקצתו", "אבוד", "מותר"]) ∧
    (¬ ∃ byLoss : Nat → Prop, ∀ d n t, allowed d n t ↔ byLoss n) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rule,h⟩
  have ht := (h true 1 1).mp ⟨rfl,by decide,by decide⟩
  have hf := (h false 1 1).mpr ht
  exact Bool.false_ne_true hf.1

end Talmud.DetachedCropsAndPartialLoss
