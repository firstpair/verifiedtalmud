import VerifiedTalmud.Catalog
/-! 129b:15–16. In an olive-bulk of flesh or a barley-grain of bone that separates from a limb of the living; the flags mark flesh and the two rulings. Rabbi Eliezer declares the flesh impure and the bone pure, Rabbi Nehunya ben HaKana the reverse, Rabbi Yehoshua both pure. The second flag is Rabbi Eliezer’s ruling, the third Rabbi Nehunya’s. -/
namespace Talmud.FleshAndBoneFromALivingLimb
open Catalog

def paragraph15 : List String := ["ומאי", "איכא", "בין", "אבר", "מן", "החי", "לאבר", "מן", "המת", "כזית", "בשר", "ועצם", "כשעורה", "הפורש", "מאבר", "מן", "החי", "איכא", "בינייהו"]
def paragraph16 : List String := ["דתנן", "כזית", "בשר", "הפורש", "מאבר", "מן", "החי", "ר'", "אליעזר", "מטמא", "ור'", "נחוניא", "בן", "הקנה", "ור'", "יהושע", "מטהרין", "עצם", "כשעורה", "הפורש", "מאבר", "מן", "החי", "ר'", "נחוניא", "מטמא", "רבי", "אליעזר", "ור'", "יהושע", "מטהרין"]

def words : List String := paragraph15 ++ paragraph16
abbrev impure (isFlesh eliezerView nehunyaView : Bool) := if isFlesh then eliezerView else nehunyaView
abbrev oliveFleshIsBarleyBone : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 27).take 1 = ["אליעזר"]) else
  if p = «rabbi-nehunya-b-hakanah» then decide ((words.drop 30).take 3 = ["נחוניא", "בן", "הקנה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 34).take 1 = ["יהושע"]) else
  false

theorem textualCase (e n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-nehunya-b-hakanah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 10 = ["כזית", "בשר", "ועצם", "כשעורה", "הפורש", "מאבר", "מן", "החי", "איכא", "בינייהו"]) ∧
    (impure true e n = e ∧ impure false e n = n) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases n <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-nehunya-b-hakanah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 43).take 4 = ["נחוניא", "מטמא", "רבי", "אליעזר"]) ∧
    (impure true true false = true ∧ impure false true false = false ∧ impure f false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FleshAndBoneFromALivingLimb
