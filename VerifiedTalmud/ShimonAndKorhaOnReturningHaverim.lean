import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 31a:2–4. Rabbi Shimon (ר״ש in a baraita, taken as Shimon bar Yoḥai) and Rabbi Yehoshua ben Korḥa accept them either way, citing “Return, you backsliding children.” The other version accepts only those who kept the rules in private. The flag marks private observance. At first the Sages said that he is not accepted; later they said he is like anyone else. The first flag marks the later rule, the second that he resigned. -/
namespace Talmud.ShimonAndKorhaOnReturningHaverim
open Catalog

def paragraph2 : List String := ["איכא", "דאמרי", "אם", "עשו", "דבריהן", "במטמוניות", "מקבלין", "אותן", "בפרהסיא", "אין", "מקבלין", "אותן"]
def paragraph3 : List String := ["ר\"ש", "ור'", "יהושע", "בן", "קרחה", "אומרים", "בין", "כך", "ובין", "כך", "מקבלין", "אותן", "משום", "שנאמר", "(ירמיהו", "ג,", "יד)", "שובו", "בנים", "שובבים", "א\"ר", "יצחק", "איש", "כפר", "עכו", "אמר", "ר'", "יוחנן", "הלכה", "כאותו", "הזוג"]
def paragraph4 : List String := ["ת\"ר", "בראשונה", "היו", "אומרים", "חבר", "ונעשה", "גבאי", "דוחין", "אותו", "מחבירתו", "פירש", "אין", "מקבלין", "אותו", "חזרו", "לומר", "פירש", "הרי", "הוא", "ככל", "אדם"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev accepted (p : Person) (privatelyKept : Bool) : Bool := if p = «shimon-bar-yochai» ∨ p = «rabbi-yehoshua-b-korha» then true else privatelyKept
abbrev resignedAccepted (laterRule resigned : Bool) : Bool := laterRule && resigned

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 1 = ["ר\"ש"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 14).take 3 = ["יהושע", "בן", "קרחה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-of-kfar-akko» then decide ((paragraph3.drop 21).take 4 = ["יצחק", "איש", "כפר", "עכו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((paragraph3.drop 25).take 3 = ["אמר", "ר'", "יוחנן"]) else
  false

theorem textualCase (k : Bool) :
    (participant «rabbi-yitzhak-of-kfar-akko» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 12).take 12 = ["ר\"ש", "ור'", "יהושע", "בן", "קרחה", "אומרים", "בין", "כך", "ובין", "כך", "מקבלין", "אותן"]) ∧
    (accepted «shimon-bar-yochai» k = true ∧ accepted «rabbi-yehoshua-b-korha» k = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (r : Bool) :
    (participant «rabbi-yitzhak-of-kfar-akko» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 57).take 7 = ["חזרו", "לומר", "פירש", "הרי", "הוא", "ככל", "אדם"]) ∧
    (resignedAccepted true r = r ∧ resignedAccepted false r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShimonAndKorhaOnReturningHaverim
