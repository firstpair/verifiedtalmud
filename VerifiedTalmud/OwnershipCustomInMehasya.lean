import VerifiedTalmud.Catalog
/-! 119b:20. Use the aligned reading Rav Yehuda. The rule depends on whether locals insist on ownership of the particular crop. Assume the reported local insistence covers both listed crops. Ravina’s numbered identity remains open. -/
namespace Talmud.OwnershipCustomInMehasya
open Catalog

def words : List String := ["א\"ר", "יהודה", "כשות", "וחזיז", "אין", "בהם", "משום", "גזל", "באתרא", "דקפדי", "יש", "בהן", "משום", "גזל", "אמר", "רבינא", "ומתא", "מחסיא", "אתרא", "דקפדי", "הוא"]

inductive Produce where | dodder | greenGrain deriving DecidableEq
abbrev subjectToTheftRule (particular : Produce → Prop) (crop : Produce) := particular crop

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 2).take 6 = ["כשות", "וחזיז", "אין", "בהם", "משום", "גזל"] ∧
     (words.drop 8).take 6 = ["באתרא", "דקפדי", "יש", "בהן", "משום", "גזל"]) ∧
    (∃ p : Produce → Prop, subjectToTheftRule p .dodder ∧ ¬ subjectToTheftRule p .greenGrain) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun x => x = .dodder, rfl, by decide⟩

theorem consequence (p : Produce → Prop) (localFact : ∀ crop, p crop) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 14).take 7 = ["אמר", "רבינא", "ומתא", "מחסיא", "אתרא", "דקפדי", "הוא"]) ∧
    (subjectToTheftRule p .dodder ∧ subjectToTheftRule p .greenGrain) := by
  refine ⟨by decide, ?_⟩
  exact ⟨localFact _, localFact _⟩

end Talmud.OwnershipCustomInMehasya
