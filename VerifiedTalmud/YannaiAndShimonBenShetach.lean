import VerifiedTalmud.Catalog
/-! 48a:5. The first flag says he had killed the Sages, the second that Shimon ben Shetaḥ was brought. Having killed the Sages, he had no one unless Shimon was brought. The queen, after Yannai swore not to harm him, brought her brother Shimon ben Shetaḥ. -/
namespace Talmud.YannaiAndShimonBenShetach
open Catalog

def words : List String := ["ינאי", "מלכא", "ומלכתא", "כריכו", "ריפתא", "בהדי", "הדדי", "ומדקטל", "להו", "לרבנן", "לא", "הוה", "ליה", "איניש", "לברוכי", "להו", "אמר", "לה", "לדביתהו", "מאן", "יהיב", "לן", "גברא", "דמברך", "לן", "אמרה", "ליה", "אשתבע", "לי", "דאי", "מייתינא", "לך", "גברא", "דלא", "מצערת", "ליה", "אשתבע", "לה", "אייתיתיה", "לשמעון", "בן", "שטח", "אחוה", "אותביה", "בין", "דידיה", "לדידה", "אמר", "ליה", "חזית", "כמה", "יקרא", "עבדינא", "לך", "אמר", "ליה", "לאו", "את", "קא", "מוקרת", "לי", "אלא", "אורייתא", "היא", "דמוקרא", "לי", "דכתיב", "(משלי", "ד,", "ח)", "סלסלה", "ותרוממך", "תכבדך", "כי", "תחבקנה", "אמר", "ליה", "קא", "חזית", "דלא", "מקבל", "מרות"]

abbrev blesserAvailable (killedSages broughtShimon : Bool) : Bool := !killedSages || broughtShimon

def inPassage (p : Person) : Bool :=
  if p = «yannai» then decide ((words.drop 0).take 2 = ["ינאי", "מלכא"]) else
  if p = «shimon-b-shetach» then decide ((words.drop 39).take 3 = ["לשמעון", "בן", "שטח"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «yannai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 7).take 9 = ["ומדקטל", "להו", "לרבנן", "לא", "הוה", "ליה", "איניש", "לברוכי", "להו"]) ∧
    (blesserAvailable true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (k : Bool) :
    (inPassage «yannai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 38).take 5 = ["אייתיתיה", "לשמעון", "בן", "שטח", "אחוה"]) ∧
    (blesserAvailable k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.YannaiAndShimonBenShetach
