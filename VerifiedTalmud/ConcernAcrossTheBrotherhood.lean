import VerifiedTalmud.Catalog
/-! 105b:12. Complete Rabbi Yoḥanan’s report from 106a. Number brothers from zero in birth order. Every surviving brother falls within the warning, whatever his age. The continuation discusses special concern after the eldest or youngest dies. A brother strictly between them is included under either circumstance. -/
namespace Talmud.ConcernAcrossTheBrotherhood
open Catalog

def words : List String := ["וא\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "אחד", "מן", "האחין", "שמת"]

abbrev concerned252 (size lost member : Nat) := lost < size ∧ member < size ∧ member ≠ lost

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n d i : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 3 = ["חייא", "בר", "אבא"] ∧
     (words.drop 5).take 5 = ["יוחנן", "אחד", "מן", "האחין", "שמת"]) ∧
    (d < n → i < n → (concerned252 n d i ↔ i ≠ d)) := by
  refine ⟨by decide, ?_⟩
  unfold concerned252
  omega

theorem consequence (last i : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["אחד", "מן", "האחין", "שמת"]) ∧
    (0 < i → i < last → concerned252 (last+1) 0 i ∧ concerned252 (last+1) last i) := by
  refine ⟨by decide, ?_⟩
  unfold concerned252
  omega

end Talmud.ConcernAcrossTheBrotherhood
