import VerifiedTalmud.Catalog
/-! 90b:2. A true flag marks ground already sown. The two measures in the contradiction are assigned to the two cases without deciding which is larger. The flags mark a single seed and carrying for sowing. Only their combination is excluded by the reason given. -/
namespace Talmud.SownManureMeasure
open Catalog

def words : List String := ["גמ׳", "ורמינהי", "זבל", "וחול", "הדק", "כדי", "לזבל", "קלח", "של", "כרוב", "דברי", "ר\"ע", "וחכמים", "אומרים", "כדי", "לזבל", "כרישא", "אמר", "רב", "פפא", "הא", "דזריע", "הא", "דלא", "זריע", "לפי", "שאין", "אדם", "טורח", "להוציא", "נימא", "אחת", "לזריעה:"]

abbrev stalkMeasure (sown : Bool) := sown
abbrev worthwhile (single forSowing : Bool) := !(single && forSowing)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 19).take 1 = ["פפא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 20).take 5 = ["הא", "דזריע", "הא", "דלא", "זריע"]) ∧
    (stalkMeasure a ≠ stalkMeasure b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 25).take 8 = ["לפי", "שאין", "אדם", "טורח", "להוציא", "נימא", "אחת", "לזריעה:"]) ∧
    (worthwhile s f = false ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.SownManureMeasure
