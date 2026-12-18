import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10a:1–3. “Covered with blood” means they would lie in wait to kill. The first flag says the region is Gilead across the Jordan, the second that murderers are common there; together they explain the extra cities. Rabbi Elazar is the Amora, identification assumed from the plain name. Murderers are common in Shechem too, as Hosea says the band of priests murders on the way to Shechem. The first flag says the city is the middle one, the second that murderers are common there. -/
namespace Talmud.AmbushersOfGileadAndShechem
open Catalog

def paragraph1 : List String := ["דכתיב", "(הושע", "ו,", "ח)", "גלעד", "קרית", "פועלי", "און", "עקובה", "מדם", "מאי", "עקובה", "מדם", "א\"ר", "אלעזר", "שהיו", "עוקבין", "להרוג", "נפשות"]
def paragraph2 : List String := ["ומאי", "שנא", "מהאי", "גיסא", "ומהאי", "גיסא", "דמרחקי", "ומאי", "שנא", "מציעאי", "דמקרבי"]
def paragraph3 : List String := ["אמר", "אביי", "בשכם", "נמי", "שכיחי", "רוצחים", "דכתיב", "(הושע", "ו,", "ט)", "וכחכי", "איש", "גדודים", "חבר", "כהנים", "דרך", "ירצחו", "שכמה", "וגו'", "מאי", "חבר", "כהנים", "א\"ר", "אלעזר", "שהיו", "מתחברין", "להרוג", "נפשות", "ככהנים", "הללו", "שמתחברין", "לחלוק", "תרומות", "בבית", "הגרנות"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev moreRefuge (transjordan murderersCommon : Bool) : Bool := transjordan && murderersCommon
abbrev nearRefuge (middleRegion murderersCommon : Bool) : Bool := middleRegion && murderersCommon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 14).take 3 = ["אלעזר", "שהיו", "עוקבין"]) else
  if p = «abaye» then decide ((words.drop 30).take 3 = ["אמר", "אביי", "בשכם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((paragraph1.drop 1).take 1 = ["(הושע"]) else
  false

theorem textualCase (t : Bool) :
    (participant «hoshea-(the-prophet)» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 3 = ["מאי", "עקובה", "מדם"]) ∧
    (moreRefuge true true = true ∧ moreRefuge t false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (participant «hoshea-(the-prophet)» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 32).take 4 = ["בשכם", "נמי", "שכיחי", "רוצחים"]) ∧
    (nearRefuge true true = true ∧ nearRefuge m false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AmbushersOfGileadAndShechem
