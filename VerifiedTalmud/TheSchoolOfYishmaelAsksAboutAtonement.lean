import VerifiedTalmud.Catalog
/-! 64a:23. The school of Yishmael asks about Israel in that generation. The demonstrative limits the question to the narrative under discussion. The opening word of the question recurs at the end as the introduction to the reason. The reason follows on 64b. -/
namespace Talmud.TheSchoolOfYishmaelAsksAboutAtonement
open Catalog

def words : List String := ["תנא", "דבי", "רבי", "ישמעאל", "מפני", "מה", "הוצרכו", "ישראל", "שבאותו", "הדור", "כפרה", "מפני"]

abbrev inquiry120 := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["תנא", "דבי", "רבי", "ישמעאל"] ∧
     (words.drop 4).take 7 = ["מפני", "מה", "הוצרכו", "ישראל", "שבאותו", "הדור", "כפרה"]) ∧
    (inquiry120.take 2 = ["מפני","מה"] ∧ (inquiry120.drop 3).take 3 = ["ישראל","שבאותו","הדור"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 2 = ["כפרה", "מפני"]) ∧
    (inquiry120.head? = inquiry120.getLast? ∧ inquiry120.drop 6 = ["כפרה","מפני"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSchoolOfYishmaelAsksAboutAtonement
