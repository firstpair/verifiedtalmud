import VerifiedTalmud.Catalog
/-! 61b:3–4. The flag says the appliance is an oven. Three handbreadths under an oven, one under a stove. The first flag says he kept the distances, the second that damage was done. The cited mishna makes him pay in any case; the Gemara asks how this fits Rabbi Shimon, who is held to have no fixed limit for fire. ר״ש is the Mishnah’s Rabbi Shimon bar Yoḥai. -/
namespace Talmud.ShimonAndTheOvenUnderTheCeiling
open Catalog

def paragraph3 : List String := ["גמ׳", "ולית", "ליה", "לר\"ש", "שיעורא", "בדליקה"]
def paragraph4 : List String := ["והתנן", "לא", "יעמיד", "אדם", "תנור", "בתוך", "הבית", "אלא", "אם", "כן", "יש", "על", "גבו", "גובה", "ד'", "אמות", "היה", "מעמידו", "בעלייה", "עד", "שיהא", "תחתיו", "מעזיבה", "שלשה", "טפחים", "ובכירה", "טפח", "ואם", "הזיק", "משלם", "מה", "שהזיק"]

def words : List String := paragraph3 ++ paragraph4
abbrev plaster (oven : Bool) : Nat := if oven then 3 else 1
abbrev pays (keptLimits damaged : Bool) : Bool := damaged

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["לר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 8 = ["עד", "שיהא", "תחתיו", "מעזיבה", "שלשה", "טפחים", "ובכירה", "טפח"]) ∧
    (plaster true = 3 ∧ plaster false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 5 = ["ואם", "הזיק", "משלם", "מה", "שהזיק"]) ∧
    (pays k true = true ∧ pays k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ShimonAndTheOvenUnderTheCeiling
