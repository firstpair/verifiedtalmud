import VerifiedTalmud.Catalog
/-! 90a:10. The flags mark that the creature is one of those listed (mekek, tekhakh, ila, pe, ha) and that it was swallowed. Each listed insect is a danger to one who swallows it. The speaker, written א״ר יהודה, is left unnamed here. The flags mark that the student ate figs and that he swallowed the pe insect in them. Rabbi Yoḥanan attributes the death to the pe. -/
namespace Talmud.InsectsThatEndanger
open Catalog

def words : List String := ["מקק", "ספרים", "ומקק", "מטפחת:", "א\"ר", "יהודה", "מקק", "דסיפרי", "תכך", "דשיראי", "ואילא", "דעינבי", "ופה", "דתאני", "והה", "דרימוני", "כולהו", "סכנתא", "ההוא", "תלמידא", "דהוה", "יתיב", "קמיה", "דר'", "יוחנן", "הוה", "קאכיל", "תאיני", "אמר", "ליה", "רבי", "קוצין", "יש", "בתאנים", "א\"ל", "קטליה", "פה", "לדין:"]

abbrev dangerous (listedInsect swallowed : Bool) : Bool := listedInsect && swallowed
abbrev killedBy (ateFigs swallowedPe : Bool) : Bool := ateFigs && swallowedPe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוחנן"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 2 = ["כולהו", "סכנתא"]) ∧
    (dangerous l s = true ↔ l = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (f p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 3 = ["קטליה", "פה", "לדין:"]) ∧
    (killedBy f p = true → p = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.InsectsThatEndanger
