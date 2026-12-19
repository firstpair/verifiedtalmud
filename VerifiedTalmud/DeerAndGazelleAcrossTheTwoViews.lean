import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:25. The transition refers back to Rav Mari son of Rav Kahana. Disqualified consecrated animals are compared with gazelle and deer for redemption of a firstborn donkey. A separate analogy matters precisely without another bar. The continuation on 12b applies the same wording to his view as a possible answer. If accepted, the analogy removes dependence on a dispute about overlapping restrictions. -/
namespace Talmud.DeerAndGazelleAcrossTheTwoViews
open Catalog

def words : List String := ["השתא", "דאתית", "להכי"]

def context12ap24 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "מי", "זוטר", "מאי", "דכתיב", "בהו", "כצבי", "וכאיל", "מה", "צבי", "ואיל", "אין", "פודין", "אף", "פסולי", "המוקדשין", "אין", "פודין"]
def context12bp1 : List String := ["לר'", "שמעון", "נמי", "צבי", "ואיל", "כתיב", "בהו"]
def barred (overlap analogy : Bool) := overlap || analogy
def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((context12ap24.drop 1).take 5 = ["רב", "מרי", "בריה", "דרב", "כהנא"]) else
  if p = «shimon-bar-yochai» then decide ((context12bp1.drop 0).take 2 = ["לר'", "שמעון"]) else
  false

theorem textualCase (overlap : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 0).take 3 = ["השתא", "דאתית", "להכי"]) ∧
    (((context12ap24.drop 13).take 10 = ["מה", "צבי", "ואיל", "אין", "פודין", "אף", "פסולי", "המוקדשין", "אין", "פודין"]) ∧ (barred overlap true ≠ barred overlap false ↔ overlap = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases overlap <;> decide

theorem consequence (a b analogy : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["השתא", "דאתית", "להכי"]) ∧
    (((context12ap24.drop 13).take 10 = ["מה", "צבי", "ואיל", "אין", "פודין", "אף", "פסולי", "המוקדשין", "אין", "פודין"] ∧ (context12bp1.drop 2).take 5 = ["נמי", "צבי", "ואיל", "כתיב", "בהו"]) ∧ ((barred a analogy ≠ barred b analogy) ↔ a ≠ b ∧ analogy = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases analogy <;> decide

end Talmud.DeerAndGazelleAcrossTheTwoViews
