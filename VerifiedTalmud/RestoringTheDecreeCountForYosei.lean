import VerifiedTalmud.Catalog
/-! 16b:9. Assume the disputed decree would contribute one toward the aligned target of eighteen. Count the proposed additional decree once and omit the disputed one for Rabbi Yosei. -/
namespace Talmud.RestoringTheDecreeCountForYosei
open Catalog

def words : List String := ["ולר'", "יוסי", "דאמר", "מחלוקת", "עדיין", "במקומה", "עומדת", "בצרי", "להו", "א\"ר", "נחמן", "בר", "יצחק", "אף", "בנות", "כותים", "נדות", "מעריסתן", "בו", "ביום", "גזרו:"]

abbrev tally (common : Nat) (disputed replacement : Bool) := common + disputed.toNat + replacement.toNat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ולר'", "יוסי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 10).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 9 = ["ולר'", "יוסי", "דאמר", "מחלוקת", "עדיין", "במקומה", "עומדת", "בצרי", "להו"]) ∧
    (tally n true false = 18 → tally n false false = 17) := by
  refine ⟨by decide, ?_⟩
  simp [tally]

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 9).take 4 = ["א\"ר", "נחמן", "בר", "יצחק"] ∧
     (words.drop 18).take 3 = ["בו", "ביום", "גזרו:"]) ∧
    (tally n false true = tally n true false) := by
  refine ⟨by decide, ?_⟩
  simp [tally]

end Talmud.RestoringTheDecreeCountForYosei
