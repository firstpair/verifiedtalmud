import VerifiedTalmud.Catalog
/-! 75a:12. The flags record the two blemishes Rav Ḥisda reports. The measure taught by Rabbi Natan at the end is not modeled. The model covers only these two conditions. -/
namespace Talmud.ScarAndVoiceBlemish
open Catalog

def words : List String := ["א\"ר", "חסדא", "הא", "מילתא", "מגברא", "רבה", "שמיע", "לי", "ומנו", "ר'", "שילא", "נשכה", "כלב", "ונעשה", "מקומו", "צלקת", "הרי", "זה", "מום", "א\"ר", "חסדא", "קול", "עבה", "באשה", "ה\"ז", "מום", "שנאמר", "(שיר", "השירים", "ב,", "יד)", "כי", "קולך", "ערב", "ומראך", "נאוה:", "תני", "ר'", "נתן", "ביראה", "בין", "דדי", "אשה", "טפח", "סבר", "רב", "אחא", "בריה", "דרבא", "קמיה", "דרב", "אשי", "למימר", "טפח", "למעליותא", "א\"ל", "רב", "אשי", "גבי", "מומין", "תניא", "וכמה", "אמר", "אביי", "שלש", "אצבעות"]

abbrev blemish (scar thickVoice : Bool) := scar || thickVoice

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 1 = ["חסדא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 38).take 1 = ["נתן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 11).take 8 = ["נשכה", "כלב", "ונעשה", "מקומו", "צלקת", "הרי", "זה", "מום"]) ∧
    (blemish true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s v : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 21).take 3 = ["קול", "עבה", "באשה"]) ∧
    (blemish s v = false ↔ s = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

end Talmud.ScarAndVoiceBlemish
