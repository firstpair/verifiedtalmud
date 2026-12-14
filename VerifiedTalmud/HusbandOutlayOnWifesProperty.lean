import VerifiedTalmud.Catalog
/-! 80a:4–6. The first flag marks a minor wife, whose husband is treated like one who spends on another’s property. The second marks a husband who ate produce of the property. The Rabbis tell Rabbi Ami that the single dinar came from the principal, so the case counts as spending without eating: he swears how much he spent and collects. Had he eaten produce, what he spent he spent. -/
namespace Talmud.HusbandOutlayOnWifesProperty
open Catalog

def paragraph4 : List String := ["א\"ר", "יעקב", "אמר", "רב", "חסדא", "המוציא", "הוצאות", "על", "נכסי", "אשתו", "קטנה", "כמוציא", "על", "נכסי", "אחר", "דמי", "מ\"ט", "עבדו", "בה", "רבנן", "תקנתא", "כי", "היכי", "דלא", "ניפסדינהו:"]
def paragraph5 : List String := ["ההיא", "איתתא", "דנפלו", "לה", "ארבע", "מאה", "זוזי", "בי", "חוזאי", "אזיל", "גברא", "אפיק", "שית", "מאה", "אייתי", "ארבע", "מאה", "בהדי", "דקאתי", "איצטריך", "ליה", "חד", "זוזא", "ושקל", "מנייהו", "אתא", "לקמיה", "דר'", "אמי", "א\"ל", "מה", "שהוציא", "הוציא", "ומה", "שאכל", "אכל"]
def paragraph6 : List String := ["אמרו", "ליה", "רבנן", "לר'", "אמי", "ה\"מ", "היכא", "דקאכיל", "פירא", "הא", "קרנא", "קאכיל", "והוצאה", "היא", "א\"כ", "הוה", "ליה", "הוציא", "ולא", "אכל", "ישבע", "כמה", "הוציא", "ויטול:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev recovers (wifeMinor ateProduce : Bool) := wifeMinor || !ateProduce

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 63).take 3 = ["רבנן", "לר'", "אמי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 5).take 11 = ["המוציא", "הוצאות", "על", "נכסי", "אשתו", "קטנה", "כמוציא", "על", "נכסי", "אחר", "דמי"]) ∧
    (recovers true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 78).take 6 = ["הוציא", "ולא", "אכל", "ישבע", "כמה", "הוציא"]) ∧
    (recovers false false = true ∧ recovers false true = false ∧ recovers m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HusbandOutlayOnWifesProperty
