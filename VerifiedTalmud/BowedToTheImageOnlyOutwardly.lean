import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:9–10. The first flag marks eating at the feast, the second living in Shushan. If the feast were the cause, only those in Shushan would deserve death. רשב״י is the abbreviation of Rabbi Shimon bar Yoḥai. The first flag marks outward bowing, the second inner conviction. They bowed only for appearance, so God dealt with them only for appearance. -/
namespace Talmud.BowedToTheImageOnlyOutwardly
open Catalog

def paragraph9 : List String := ["שאלו", "תלמידיו", "את", "רשב\"י", "מפני", "מה", "נתחייבו", "שונאיהן", "של", "ישראל", "שבאותו", "הדור", "כליה", "אמר", "להם", "אמרו", "אתם", "אמרו", "לו", "מפני", "שנהנו", "מסעודתו", "של", "אותו", "רשע", "אם", "כן", "שבשושן", "יהרגו", "שבכל", "העולם", "כולו", "אל", "יהרגו", "אמרו", "לו", "אמור", "אתה", "אמר", "להם", "מפני", "שהשתחוו", "לצלם"]
def paragraph10 : List String := ["אמרו", "לו", "וכי", "משוא", "פנים", "יש", "בדבר", "אמר", "להם", "הם", "לא", "עשו", "אלא", "לפנים", "אף", "הקב\"ה", "לא", "עשה", "עמהן", "אלא", "לפנים", "והיינו", "דכתיב", "(איכה", "ג,", "לג)", "כי", "לא", "ענה", "מלבו:"]

def words : List String := paragraph9 ++ paragraph10
abbrev deservesByFeast (ate inShushan : Bool) : Bool := ate && inShushan
abbrev destroyed (outward inner : Bool) : Bool := outward && inner

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["רשב\"י"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((paragraph9.drop 21).take 4 = ["מסעודתו", "של", "אותו", "רשע"]) else
  false

theorem textualCase (s : Bool) :
    (participant «ahasuerus» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 9 = ["אם", "כן", "שבשושן", "יהרגו", "שבכל", "העולם", "כולו", "אל", "יהרגו"]) ∧
    (deservesByFeast true false = false ∧ deservesByFeast true true = true ∧ deservesByFeast false s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (participant «ahasuerus» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 52).take 5 = ["הם", "לא", "עשו", "אלא", "לפנים"]) ∧
    (destroyed o false = false ∧ destroyed true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BowedToTheImageOnlyOutwardly
