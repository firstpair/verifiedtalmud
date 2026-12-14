import VerifiedTalmud.Catalog
/-! 66a:7–8. Number those named in order from one. A collective vow falls entirely once one is released; in a list, releasing one frees him and those after him, so releasing the last frees only the last. Rabbi Shimon, for whom one false oath to several people brings an offering for each only when he swore to each separately. Rabbi Shimon is named only by an abbreviation and is not linked. -/
namespace Talmud.VowAgainstSeveralReleasedInPart
open Catalog

def paragraph7 : List String := ["גמ׳", "הותר", "האחרון", "האחרון", "מותר", "וכולן", "אסורין", "מאן", "תנא"]
def paragraph8 : List String := ["אמר", "רבא", "ר\"ש", "היא", "דאמר", "עד", "שיאמר", "שבועה", "לכל", "אחד", "ואחד"]

def words : List String := paragraph7 ++ paragraph8
abbrev freed (collective : Bool) (released position : Nat) : Bool := collective || decide (released ≤ position)
abbrev offerings (eachSworn : Bool) (people : Nat) : Nat := if eachSworn then people else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  false

theorem textualCase (r i n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 6 = ["הותר", "האחרון", "האחרון", "מותר", "וכולן", "אסורין"]) ∧
    (freed true r i = true ∧ (1 ≤ i → i < n → freed false 1 i = true ∧ freed false n i = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by simp [freed], ?_⟩; intro h1 h2; simp [freed] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["עד", "שיאמר", "שבועה", "לכל", "אחד", "ואחד"]) ∧
    (offerings true n = n ∧ offerings false n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]

end Talmud.VowAgainstSeveralReleasedInPart
