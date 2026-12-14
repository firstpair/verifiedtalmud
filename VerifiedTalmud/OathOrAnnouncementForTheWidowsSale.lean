import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 98a:3–4. He is in doubt about the oath only; the announcement, he explains, is settled. A widow who appraised property for herself has accomplished nothing; the first flag marks such an appraisal and the second a sale through the court. -/
namespace Talmud.OathOrAnnouncementForTheWidowsSale
open Catalog

def paragraph3 : List String := ["שלח", "ליה", "רבה", "בריה", "דרבא", "לרב", "יוסף", "מוכרת", "שלא", "בב\"ד", "צריכה", "שבועה", "או", "אין", "צריכה", "שבועה", "ותבעי", "לך", "הכרזה"]
def paragraph4 : List String := ["אמר", "ליה", "הכרזה", "לא", "קמיבעיא", "לי", "דא\"ר", "זירא", "אמר", "רב", "נחמן", "אלמנה", "ששמה", "לעצמה", "לא", "עשתה", "ולא", "כלום"]

def words : List String := paragraph3 ++ paragraph4
abbrev inDoubt (aboutOath aboutAnnouncement : Bool) := aboutOath && !aboutAnnouncement
abbrev saleEffective (appraisedForHerself inCourt : Bool) := inCourt || !appraisedForHerself

def inPassage (p : Person) : Bool :=
  if p = «rabba-son-of-rava» then decide ((words.drop 2).take 3 = ["רבה", "בריה", "דרבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 1 = ["יוסף"]) else
  if p = «rav-zera» then decide ((words.drop 26).take 1 = ["זירא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 29).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rabba-son-of-rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 6 = ["צריכה", "שבועה", "או", "אין", "צריכה", "שבועה"]) ∧
    (inDoubt true false = true ∧ inDoubt false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabba-son-of-rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 30).take 7 = ["אלמנה", "ששמה", "לעצמה", "לא", "עשתה", "ולא", "כלום"]) ∧
    (saleEffective true false = false ∧ saleEffective false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathOrAnnouncementForTheWidowsSale
