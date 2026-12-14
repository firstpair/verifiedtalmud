import VerifiedTalmud.Catalog
/-! 6b:28. The flags mark afternoon, evening and morning prayer. The afternoon prayer is the Gemara’s starting point; Rabbi Yoḥanan adds the evening. He adds the morning prayer instead, citing “Lord, in the morning You hear my voice”. -/
namespace Talmud.VigilanceInEveningAndMorning
open Catalog

def words : List String := ["ר'", "יוחנן", "אמר", "אף", "בתפלת", "ערבית", "שנאמר", "(תהלים", "קמא,", "ב)", "תכון", "תפלתי", "קטרת", "לפניך", "משאת", "כפי", "מנחת", "ערב", "רב", "נחמן", "בר", "יצחק", "אמר", "אף", "תפלת", "שחרית", "שנאמר", "(תהלים", "ה,", "ד)", "ה'", "בקר", "תשמע", "קולי", "בקר", "אערך", "לך", "ואצפה:"]

abbrev guarded (afternoon evening morning : Bool) : Nat := (if afternoon then 1 else 0) + (if evening then 1 else 0) + (if morning then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 18).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 3).take 3 = ["אף", "בתפלת", "ערבית"]) ∧
    (guarded true true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 23).take 3 = ["אף", "תפלת", "שחרית"]) ∧
    (guarded true false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VigilanceInEveningAndMorning
