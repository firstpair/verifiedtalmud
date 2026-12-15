import VerifiedTalmud.Catalog
/-! 31b:5. First flag: he served her with his body; second: he bore humiliation from her in silence. He bent so she could climb on him into her bed, yet the Sages said he had not reached half of honor. The same flags. Had she thrown his purse into the sea before him and he not shamed her, that would be honor. -/
namespace Talmud.HalfOfHonorForHisMother
open Catalog

def words : List String := ["רבי", "טרפון", "הוה", "ליה", "ההיא", "אמא", "דכל", "אימת", "דהות", "בעיא", "למיסק", "לפוריא", "גחין", "וסליק", "לה", "וכל", "אימת", "דהות", "נחית", "נחתת", "עלויה", "אתא", "וקא", "משתבח", "בי", "מדרשא", "אמרי", "ליה", "עדיין", "לא", "הגעת", "לחצי", "כיבוד", "כלום", "זרקה", "ארנקי", "בפניך", "לים", "ולא", "הכלמתה"]

abbrev fullHonor (servesBody bearsHumiliation : Bool) : Bool := servesBody && bearsHumiliation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 1).take 1 = ["טרפון"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 12).take 3 = ["גחין", "וסליק", "לה"]) ∧
    (fullHonor true false = false ∧ fullHonor false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 33).take 7 = ["כלום", "זרקה", "ארנקי", "בפניך", "לים", "ולא", "הכלמתה"]) ∧
    (fullHonor true true = true ∧ fullHonor s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HalfOfHonorForHisMother
