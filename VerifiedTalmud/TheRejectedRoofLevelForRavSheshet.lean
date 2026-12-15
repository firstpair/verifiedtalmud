import VerifiedTalmud.Catalog
/-! 100a:8. Use integral handbreadths above the roof as if it supplied the level of the ground. Compare roof proximity with the ground test retained for Rav Sheshet. Assume the roof is at least three handbreadths high. -/
namespace Talmud.TheRejectedRoofLevelForRavSheshet
open Catalog

def words : List String := ["פשיטא", "מהו", "דתימא", "אפילו", "לרב", "ששת", "ביתא", "כמאן", "דמלי", "דמי", "ולישתמש", "בפחות", "מג'", "סמוך", "לגג", "קמ\"ל"]

abbrev nearLevel (height level : Nat) := level ≤ height ∧ height < level + 3

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 4).take 2 = ["לרב", "ששת"]) else
  false

theorem textualCase (roof d : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 9 = ["ביתא", "כמאן", "דמלי", "דמי", "ולישתמש", "בפחות", "מג'", "סמוך", "לגג"]) ∧
    (nearLevel (roof+d) roof ↔ d ≤ 2) := by
  refine ⟨by decide, ?_⟩
  unfold nearLevel; omega

theorem consequence (roof d : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 1 = ["קמ\"ל"]) ∧
    (3 ≤ roof → d < 3 → nearLevel (roof+d) roof ∧ ¬ nearLevel (roof+d) 0) := by
  refine ⟨by decide, ?_⟩
  unfold nearLevel; omega

end Talmud.TheRejectedRoofLevelForRavSheshet
