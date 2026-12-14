import VerifiedTalmud.Catalog
/-! 73b:3–4. The flags mark that the amoraim disagree and that the tannaim disagree on the same issue. Ḥizkiyya is taken to be Ḥizkiyya son of Rabbi Ḥiyya, Rabbi Yoḥanan’s colleague. Rabbi Eliezer, abbreviated here, is not linked. The first two flags mark that each leaven alone would suffice and the third that the two combined. -/
namespace Talmud.LeavenThatCombined
open Catalog

def paragraph3 : List String := ["א\"ל", "רבי", "ירמיה", "לרבי", "זירא", "לימא", "חזקיה", "ור'", "יוחנן", "בפלוגתא", "דר\"א", "ורבנן", "קמיפלגי"]
def paragraph4 : List String := ["דתנן", "שאור", "של", "חולין", "ושל", "תרומה", "שנפלו", "לתוך", "העיסה", "לא", "בזה", "כדי", "לחמץ", "ולא", "בזה", "כדי", "לחמץ", "ונצטרפו", "וחמצו"]

def words : List String := paragraph3 ++ paragraph4
abbrev parallel (amoraimDiffer tannaimDiffer : Bool) := amoraimDiffer && tannaimDiffer
abbrev leavened (firstSuffices secondSuffices combined : Bool) := firstSuffices || secondSuffices || combined

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["א\"ל", "רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 3 = ["לרבי", "זירא", "לימא"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 5).take 2 = ["לימא", "חזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["ור'", "יוחנן", "בפלוגתא"]) else
  false

theorem textualCase (a t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["בפלוגתא", "דר\"א", "ורבנן", "קמיפלגי"]) ∧
    (parallel a t = true ↔ (a = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 10 = ["לא", "בזה", "כדי", "לחמץ", "ולא", "בזה", "כדי", "לחמץ", "ונצטרפו", "וחמצו"]) ∧
    (leavened false false c = c ∧ leavened true s c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.LeavenThatCombined
