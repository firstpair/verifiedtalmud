import VerifiedTalmud.Catalog
/-! 86a:1–2. Rabbi Yehuda HaNasi and Rabbi Natan. “Until I entered the sanctuary [mikdashei]” alludes to Rav Ashi and “considered [avina]” to Ravina. Ravina is not named here, since it is not settled which Ravina is meant. -/
namespace Talmud.EndOfMishnaAndInstruction
open Catalog

def paragraph1 : List String := ["חכים", "יתקרי", "ורבי", "לא", "יתקרי", "ואסו", "דרבי", "על", "ידו", "תהא", "רבי", "ור'", "נתן", "סוף", "משנה", "רב", "אשי", "ורבינא", "סוף", "הוראה"]
def paragraph2 : List String := ["וסימנך", "(תהלים", "עג,", "יז)", "עד", "אבוא", "אל", "מקדשי", "אל", "אבינה", "לאחריתם"]

def words : List String := paragraph1 ++ paragraph2
abbrev endOfMishnah : List Person := [«rabi», «rabbi-natan-habavli»]
abbrev endOfInstruction : Person := «rav-ashi»

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 2 = ["רבי", "ור'"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 11).take 2 = ["ור'", "נתן"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 4 = ["ור'", "נתן", "סוף", "משנה"]) ∧
    (endOfMishnah = [«rabi», «rabbi-natan-habavli»] ∧ endOfMishnah.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 4 = ["עד", "אבוא", "אל", "מקדשי"]) ∧
    (endOfInstruction = «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EndOfMishnaAndInstruction
