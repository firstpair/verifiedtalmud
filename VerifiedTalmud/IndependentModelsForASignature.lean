import VerifiedTalmud.Catalog
/-! 20a:7–8. Count documents bearing the relevant signatures. For field deeds use the shorter period of uncontested possession, rounded down to complete years. Do not combine one document of each kind. Rav Shimi bar Ashi excludes exemplars in the claimant’s own possession. The reply discounts reproducing a signature exactly from a visit. Test this additional safeguard after the documentary requirements. -/
namespace Talmud.IndependentModelsForASignature
open Catalog

def paragraph7 : List String := ["אמרי", "נהרדעי", "אין", "מקיימין", "את", "השטר", "אלא", "משתי", "כתובות", "[או]", "משתי", "שדות", "והוא", "שאכלום", "בעליהן", "ג'", "שנים", "ובשופי"]
def paragraph8 : List String := ["א\"ר", "שימי", "בר", "אשי", "וביוצא", "מתחת", "יד", "אחר", "אבל", "מיד", "עצמו", "לא", "מאי", "שנא", "תחת", "יד", "עצמו", "דלא", "דלמא", "זיופי", "מזייף", "מתחת", "ידי", "אחר", "נמי", "דלמא", "אזל", "וחזא", "אתא", "וזייף", "כולי", "האי", "לא", "מצי", "מכוין"]

def words : List String := paragraph7 ++ paragraph8
def originals (contracts fields years : Nat) (quiet : Bool) :=
  2 ≤ contracts ∨ (2 ≤ fields ∧ 3 ≤ years ∧ quiet = true)
def usable (basis externalHolder : Bool) := basis && externalHolder

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 19).take 3 = ["שימי", "בר", "אשי"]) else
  false

theorem textualCase (c f y : Nat) (q : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 2).take 10 = ["אין", "מקיימין", "את", "השטר", "אלא", "משתי", "כתובות", "[או]", "משתי", "שדות"] ∧
     (words.drop 12).take 6 = ["והוא", "שאכלום", "בעליהן", "ג'", "שנים", "ובשופי"]) ∧
    ((originals c f y q ∧ c < 2) ↔ c < 2 ∧ 2 ≤ f ∧ 3 ≤ y ∧ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> simp [originals] <;> omega

theorem consequence (enough : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 18).take 12 = ["א\"ר", "שימי", "בר", "אשי", "וביוצא", "מתחת", "יד", "אחר", "אבל", "מיד", "עצמו", "לא"] ∧
     (words.drop 43).take 10 = ["דלמא", "אזל", "וחזא", "אתא", "וזייף", "כולי", "האי", "לא", "מצי", "מכוין"]) ∧
    (usable enough true ≠ usable enough false ↔ enough = true) := by
  refine ⟨by decide, ?_⟩
  cases enough <;> decide

end Talmud.IndependentModelsForASignature
