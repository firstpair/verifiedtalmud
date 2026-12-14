import VerifiedTalmud.Catalog
/-! 173b:9–10. The first flag says the guarantor undertook the obligation, the second that the giver relied on him. Then the guarantor is bound. The speaker is written א״ר הונא and is taken as the Amora Rav Huna, whom Rav Ḥisda answers. The first flag says the item was placed in the guarantor’s hand, the second that he promised to return it. Together they make an unconditional guarantee, which differs from an ordinary guarantor. -/
namespace Talmud.JudahsGuaranteeForBenjamin
open Catalog

def paragraph9 : List String := ["א\"ר", "הונא", "מנין", "לערב", "דמשתעבד", "דכתיב", "(בראשית", "מג,", "ט)", "אנכי", "אערבנו", "מידי", "תבקשנו"]
def paragraph10 : List String := ["מתקיף", "לה", "רב", "חסדא", "הא", "קבלנות", "היא", "דכתיב", "(בראשית", "מב,", "לז)", "תנה", "אותו", "על", "ידי", "ואני", "אשיבנו"]

def words : List String := paragraph9 ++ paragraph10
abbrev guarantorBound (undertook lenderReliedOnHim : Bool) := undertook && lenderReliedOnHim
abbrev unconditionalGuarantee (takesIntoHand promisesReturn : Bool) := takesIntoHand && promisesReturn

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["א\"ר", "הונא", "מנין", "לערב"]) else
  if p = «rav-chisda» then decide ((words.drop 13).take 4 = ["מתקיף", "לה", "רב", "חסדא"]) else
  false

theorem textualCase (u r : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 4 = ["אנכי", "אערבנו", "מידי", "תבקשנו"]) ∧
    (guarantorBound u r = true ↔ u = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases r <;> decide

theorem consequence (t p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 24).take 6 = ["תנה", "אותו", "על", "ידי", "ואני", "אשיבנו"]) ∧
    (unconditionalGuarantee t p = true ↔ t = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.JudahsGuaranteeForBenjamin
