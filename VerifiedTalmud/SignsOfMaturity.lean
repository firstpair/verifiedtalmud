import VerifiedTalmud.Catalog
/-! 47a:17–18. Shmuel says it is the nipple of the breast. In Rabbi Yosei’s sign, the young woman is grown when it sinks under the hand and is slow to return. The flags say it sinks and is slow to return. From when the tip of the nose whitens; since that describes an old woman, Rav Ashi reads it as when the tip of the nose splits. The flags say the tip whitens, the tip splits, and Rav Ashi’s correction is applied. Rav Ashi is written abbreviated and is not linked here. -/
namespace Talmud.SignsOfMaturity
open Catalog

def paragraph17 : List String := ["רבי", "יוסי", "אומר", "כו'", "מאי", "עוקץ", "אמר", "שמואל", "עוקצו", "של", "דד"]
def paragraph18 : List String := ["ת\"ר", "אלו", "הן", "סימני", "בגרות", "ר\"א", "בר'", "צדוק", "אומר", "משיתקשקשו", "הדדין", "ר'", "יוחנן", "בן", "ברוקה", "אומר", "משיכסיף", "ראש", "החוטם", "משיכסיף", "אזקונה", "לה", "אלא", "א\"ר", "אשי", "משיפציל", "ראש", "החוטם", "ר'", "יוסי", "אומר", "משתקיף", "העטרה", "ר\"ש", "אומר", "משנתמעך"]

def words : List String := paragraph17 ++ paragraph18
abbrev grown (sinks slowToReturn : Bool) : Bool := sinks && slowToReturn
abbrev noseSign (whitens splits ashiCorrection : Bool) : Bool := if ashiCorrection then splits else whitens

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 3 = ["אמר", "שמואל", "עוקצו"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 22).take 5 = ["ר'", "יוחנן", "בן", "ברוקה", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 8).take 3 = ["עוקצו", "של", "דד"]) ∧
    (grown true true = true ∧ grown s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 27).take 3 = ["משיכסיף", "ראש", "החוטם"]) ∧
    (noseSign true false false = true ∧ noseSign true false true = false ∧ noseSign false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignsOfMaturity
