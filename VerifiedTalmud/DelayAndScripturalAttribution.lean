import VerifiedTalmud.Catalog
/-! 9b:1. Rabbi Shmuel bar Nahmani cites Rabbi Yohanan on Eli’s sons at 9a:6. In this reading the delayed bird offerings kept the women from returning to their husbands. For the interpretation of Eli’s sons transmitted on 9a:6, separate the severity ascribed by Scripture from the literal allegation. The flags compare those two readings only. -/
namespace Talmud.DelayAndScripturalAttribution
open Catalog

def words : List String := ["ששהו", "את", "קיניהן", "מיהא", "מעלה", "עליהן", "הכתוב", "כאילו", "שכבום"]

def context9ap6 : List String := ["א\"ר", "יוחנן", "בן", "תורתא", "מפני", "מה", "חרבה", "שילה", "מפני", "שהיו", "בה", "שני", "דברים", "גלוי", "עריות", "ובזיון", "קדשים", "גלוי", "עריות", "דכתיב", "(שמואל", "א", "ב,", "כב)", "ועלי", "זקן", "מאד", "ושמע", "את", "כל", "אשר", "יעשון", "בניו", "לכל", "ישראל", "ואת", "אשר", "ישכבון", "את", "הנשים", "הצובאות", "פתח", "אהל", "מועד", "ואע\"ג", "דאמר", "ר'", "שמואל", "בר", "נחמני", "א\"ר", "יוחנן", "כל", "האומר", "בני", "עלי", "חטאו", "אינו", "אלא", "טועה", "מתוך"]
abbrev charged1762 (literal deferred : Bool) := literal || deferred
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((context9ap6.drop 46).take 4 = ["ר'", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context9ap6.drop 50).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «eli» then decide ((context9ap6.drop 54).take 2 = ["בני", "עלי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «eli» = true ∧
     (words.drop 0).take 3 = ["ששהו", "את", "קיניהן"] ∧
     (words.drop 4).take 5 = ["מעלה", "עליהן", "הכתוב", "כאילו", "שכבום"]) ∧
    (charged1762 false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l d : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «eli» = true ∧
     (words.drop 3).take 6 = ["מיהא", "מעלה", "עליהן", "הכתוב", "כאילו", "שכבום"]) ∧
    (charged1762 l d ≠ l ↔ l = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

end Talmud.DelayAndScripturalAttribution
