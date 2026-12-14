import VerifiedTalmud.Catalog
/-! 51b:14. Count each of the horse, mule, camel and donkey once. The reply excludes the white she-camel from the list reported by Rabbi Yishmael son of Rabbi Yose in his father’s name. -/
namespace Talmud.FourAnimalsHalter
open Catalog

def words : List String := ["אמר", "לפניו", "ר'", "ישמעאל", "ברבי", "יוסי", "כך", "אמר", "אבא", "ארבע", "בהמות", "יוצאות", "באפסר", "הסוס", "והפרד", "והגמל", "והחמור", "למעוטי", "מאי", "לאו", "למעוטי", "גמל", "בחטם", "לא", "למעוטי", "נאקה.", "באפסר"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 3).take 3 = ["ישמעאל", "ברבי", "יוסי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 9).take 8 = ["ארבע", "בהמות", "יוצאות", "באפסר", "הסוס", "והפרד", "והגמל", "והחמור"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 24).take 2 = ["למעוטי", "נאקה."]) ∧
    (n = 4 → n + 1 = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourAnimalsHalter
