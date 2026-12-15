import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7b:1. The first flag marks sin in public, the second a ruling that follows Rabbi Shimon and Rabbi Yehoshua ben Korḥa. Without that ruling, those who sinned in public are not accepted. ר"ש in this baraita is taken as Rabbi Shimon bar Yoḥai. Rabbi Yitzḥak of Kfar Akko says in Rabbi Yoḥanan’s name that the halakha follows that pair, so they are accepted in either case. -/
namespace Talmud.AcceptedEvenAfterPublicSin
open Catalog

def words : List String := ["בפרהסיא", "אין", "מקבלין", "אותן", "ר\"ש", "ור'", "יהושע", "בן", "קרחה", "אומרים", "בין", "כך", "ובין", "כך", "מקבלין", "שנאמר", "(ירמיהו", "ג,", "יד)", "שובו", "בנים", "שובבים", "א\"ר", "יצחק", "איש", "כפר", "עכו", "א\"ר", "יוחנן", "הלכתא", "כאותו", "הזוג:"]

abbrev accepted (publicSin followPair : Bool) : Bool := !publicSin || followPair

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["ר\"ש"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 5).take 4 = ["ור'", "יהושע", "בן", "קרחה"]) else
  if p = «rabbi-yitzhak-of-kfar-akko» then decide ((words.drop 23).take 4 = ["יצחק", "איש", "כפר", "עכו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yitzhak-of-kfar-akko» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["בפרהסיא", "אין", "מקבלין", "אותן"]) ∧
    (accepted p false = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yitzhak-of-kfar-akko» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 3 = ["הלכתא", "כאותו", "הזוג:"]) ∧
    (accepted p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AcceptedEvenAfterPublicSin
