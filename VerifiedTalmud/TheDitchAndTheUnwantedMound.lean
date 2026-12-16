import VerifiedTalmud.Catalog
/-! 14a:2. The aligned parable casts Haman as the would-be buyer and Ahasuerus as the owner eager to give the mound away. Assume the maximum mutually useful transfer. Use equal volume units. The owner’s willingness to waive payment illustrates the convergence of interests in the narrative. -/
namespace Talmud.TheDitchAndTheUnwantedMound
open Catalog

def words : List String := ["לימים", "נזדווגו", "זה", "אצל", "זה", "אמר", "לו", "בעל", "חריץ", "לבעל", "התל", "מכור", "לי", "תילך", "אמר", "לו", "טול", "אותה", "בחנם", "והלואי"]

abbrev transfer693 (mound ditch : Nat) := min mound ditch

def inPassage (p : Person) : Bool :=
  if p = «haman» then decide ((words.drop 7).take 2 = ["בעל", "חריץ"]) else
  if p = «ahasuerus» then decide ((words.drop 9).take 2 = ["לבעל", "התל"]) else
  false

theorem textualCase (m d : Nat) :
    (inPassage «haman» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 11).take 3 = ["מכור", "לי", "תילך"]) ∧
    (transfer693 m d ≤ m ∧ transfer693 m d ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold transfer693
  omega

theorem consequence (m d : Nat) :
    (inPassage «haman» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 16).take 4 = ["טול", "אותה", "בחנם", "והלואי"]) ∧
    ((m-transfer693 m d = 0 ∧ d-transfer693 m d = 0) ↔ m = d) := by
  refine ⟨by decide, ?_⟩
  unfold transfer693
  omega

end Talmud.TheDitchAndTheUnwantedMound
