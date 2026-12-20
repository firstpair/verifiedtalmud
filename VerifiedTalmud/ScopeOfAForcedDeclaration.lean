import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:9. Assume the threatening party demanded the vow only about the wife. Compare the coerced part and the added reference to the children under the two schools’ readings. For the collector, take the case without a fixed levy transmitted by Rav Ḥinnana through Rav Kahana from Shmuel. With coercion established, the stricter reading requires both a vow and a demanded term. -/
namespace Talmud.ScopeOfAForcedDeclaration
open Catalog

def words : List String := ["מתני׳", "נודרין", "להרגין", "ולחרמין", "ולמוכסין", "שהיא", "תרומה", "אף", "על", "פי", "שאינו", "תרומה", "שהן", "של", "בית", "המלך", "אף", "על", "פי", "שאינן", "של", "בית", "המלך", "בית", "שמאי", "אומרים", "בכל", "נודרין"]
def context28ap1 : List String := ["חוץ", "מבשבועה", "ובית", "הלל", "אומרים", "אף", "בשבועה"]
def context28ap2 : List String := ["בית", "שמאי", "אומרים", "לא", "יפתח", "לו", "בנדר", "ובית", "הלל", "אומרים", "אף", "יפתח", "לו", "בית", "שמאי", "אומרים", "במה", "שהוא", "מדירו", "ובית", "הלל", "אומרים", "אף", "במה", "שאינו", "מדירו"]
def context28ap3 : List String := ["כיצד", "אמר", "לו", "אמור", "קונם", "אשתי", "נהנית", "לי", "ואמר", "קונם", "אשתי", "ובני", "נהנין", "לי", "בית", "שמאי", "אומרים", "אשתו", "מותרת", "ובניו", "אסורין", "ובית", "הלל", "אומרים", "אלו", "ואלו", "מותרין:"]
def context28ap5 : List String := ["אמר", "רב", "חיננא", "אמר", "רב", "כהנא", "אמר", "שמואל", "במוכס", "שאין", "לו", "קצבה", "דבי", "ר'", "ינאי", "אמר", "במוכס", "העומד", "מאליו:"]


def withinDemand (oath demanded lenient : Bool) := lenient || (!oath && demanded)

def inPassage (p : Person) : Bool :=
  if p = «rav-hinnana-tax-collector» then decide ((context28ap5.drop 1).take 2 = ["רב", "חיננא"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context28ap5.drop 3).take 3 = ["אמר", "רב", "כהנא"]) else
  if p = «shmuel-(amora)» then decide ((context28ap5.drop 6).take 2 = ["אמר", "שמואל"]) else
  false

theorem subjects (h : Bool) :
    ((context28ap2.drop 13).take 6 = ["בית", "שמאי", "אומרים", "במה", "שהוא", "מדירו"] ∧
     (context28ap3.drop 17).take 4 = ["אשתו", "מותרת", "ובניו", "אסורין"] ∧
     (words.drop 5).take 7 = ["שהיא", "תרומה", "אף", "על", "פי", "שאינו", "תרומה"]) ∧
    (withinDemand false true h ≠ withinDemand false false h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem oath (o d : Bool) :
    (inPassage «rav-hinnana-tax-collector» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context28ap1.drop 0).take 7 = ["חוץ", "מבשבועה", "ובית", "הלל", "אומרים", "אף", "בשבועה"] ∧
     (context28ap5.drop 8).take 4 = ["במוכס", "שאין", "לו", "קצבה"] ∧
     (words.drop 4).take 1 = ["ולמוכסין"] ∧
     (words.drop 23).take 5 = ["בית", "שמאי", "אומרים", "בכל", "נודרין"]) ∧
    (withinDemand o d false ≠ withinDemand o d true ↔ o = true ∨ d = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.ScopeOfAForcedDeclaration
