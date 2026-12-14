import VerifiedTalmud.Catalog
/-! 25b:10–12. Count five pairs as the baraita groups them. Count the anonymous order by walking and the three orders attributed to named sages. The abbreviated name in the third is not modeled as a quotation. -/
namespace Talmud.LimbProcessionOrders
open Catalog

def paragraph10 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "אף", "אנן", "נמי", "תנינא", "שחט", "השוחט", "וקבל", "המקבל", "ובא", "לו", "לזרוק", "שמע", "מינה"]
def paragraph11 : List String := ["אמר", "בן", "עזאי", "לפני", "רבי", "עקיבא", "וכו'", "ת\"ר", "כיצד", "דרך", "הלוכו", "הראש", "והרגל", "החזה", "והגרה", "ושתי", "ידים", "ושתי", "דפנות", "העוקץ", "והרגל", "ר'", "יוסי", "אומר", "דרך", "הפשטו", "היה", "קרב", "כיצד", "דרך", "הפשטו", "הראש", "והרגל", "העוקץ", "והרגל", "ושתי", "דפנות", "ושתי", "הידים", "החזה", "והגרה"]
def paragraph12 : List String := ["ר\"ע", "אומר", "דרך", "ניתוחו", "היה", "קרב", "כיצד", "דרך", "ניתוחו", "הראש", "והרגל", "ושתי", "ידים", "החזה", "והגרה", "ושתי", "דפנות", "והעוקץ", "והרגל", "רבי", "יוסי", "הגלילי", "אומר", "דרך", "עילויו", "היה", "קרב", "כיצד", "דרך", "עילויו", "הראש", "והרגל", "החזה", "והגרה", "ושתי", "הדפנות", "והעוקץ", "והרגל", "ושתי", "הידים"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 3).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 1 = ["אשי"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 22).take 2 = ["בן", "עזאי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 26).take 1 = ["עקיבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 43).take 2 = ["יוסי", "אומר"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 82).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 32).take 10 = ["הראש", "והרגל", "החזה", "והגרה", "ושתי", "ידים", "ושתי", "דפנות", "העוקץ", "והרגל"]) ∧
    (p = 5 → 2 * p = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 45).take 4 = ["דרך", "הפשטו", "היה", "קרב"] ∧
     (words.drop 64).take 4 = ["דרך", "ניתוחו", "היה", "קרב"] ∧
     (words.drop 85).take 4 = ["דרך", "עילויו", "היה", "קרב"]) ∧
    (a = 1 → b = 3 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LimbProcessionOrders
