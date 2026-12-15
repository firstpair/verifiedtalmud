import VerifiedTalmud.Catalog
/-! 75b:1–2. The first flag says a hena–hena analogy links his relatives to the verses, the second that the zima–zima analogy applies. Lewdness is not written about his own relatives, so zima alone cannot reach them. By two analogies: “hena” links his relatives to hers, and “zima” then applies the law. With both, his relatives are like hers. The catalog spells his father אבדימי; the text writes אבודימי. -/
namespace Talmud.HenaHenaAndZimaZima
open Catalog

def paragraph1 : List String := ["אמר", "אביי", "הכי", "קאמר", "מנין", "לעשות", "שאר", "הבא", "ממנו", "כשאר", "הבא", "ממנה", "נאמר", "כאן", "זמה", "ונאמר", "להלן", "זמה", "וכו'", "והא", "בשאר", "דידיה", "לא", "כתיבא", "ביה", "זמה"]
def paragraph2 : List String := ["אמר", "רבא", "אמר", "לי", "רב", "יצחק", "בר", "אבודימי", "אתיא", "הנה", "הנה", "אתיא", "זמה", "זמה"]

def words : List String := paragraph1 ++ paragraph2
abbrev hisRelativesLikeHers (henaHena zimaZima : Bool) : Bool := henaHena && zimaZima

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 26).take 2 = ["אמר", "רבא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 30).take 4 = ["רב", "יצחק", "בר", "אבודימי"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 19).take 7 = ["והא", "בשאר", "דידיה", "לא", "כתיבא", "ביה", "זמה"]) ∧
    (hisRelativesLikeHers false z = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (x : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 34).take 6 = ["אתיא", "הנה", "הנה", "אתיא", "זמה", "זמה"]) ∧
    (hisRelativesLikeHers true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.HenaHenaAndZimaZima
