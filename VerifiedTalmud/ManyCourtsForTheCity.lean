import VerifiedTalmud.Catalog
/-! 112a:6. The flags mark an individual and a whole city. Rabbi Ḥama bar Yosei, citing Rabbi Oshaya, reads “that man or that woman”: individuals, not a whole city. Rabbi Ḥama bar Yosei has no catalog entry. The flags mark a whole city and the Great Court. Many courts are set up to examine them, and the Great Court concludes the judgment. -/
namespace Talmud.ManyCourtsForTheCity
open Catalog

def words : List String := ["איני", "והאמר", "ר'", "חמא", "בר", "יוסי", "א\"ר", "אושעיא", "(דברים", "יז,", "ה)", "והוצאת", "את", "האיש", "ההוא", "או", "את", "האשה", "ההיא", "איש", "ואשה", "אתה", "מוציא", "לשעריך", "ואי", "אתה", "מוציא", "כל", "העיר", "כולה", "לשעריך", "אלא", "מרבין", "להן", "בתי", "דינין", "ומעיינין", "בדיניהן", "ומסקינן", "להו", "לבית", "דין", "הגדול", "וגמרי", "להו", "לדינייהו", "וקטלי", "להו:"]

abbrev atGates (individual wholeCity : Bool) := individual && !wholeCity
abbrev manyCourts (wholeCity greatCourt : Bool) := wholeCity && greatCourt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 7).take 1 = ["אושעיא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 19).take 12 = ["איש", "ואשה", "אתה", "מוציא", "לשעריך", "ואי", "אתה", "מוציא", "כל", "העיר", "כולה", "לשעריך"]) ∧
    (atGates true false = true ∧ atGates i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 32).take 4 = ["מרבין", "להן", "בתי", "דינין"]) ∧
    (manyCourts true true = true ∧ manyCourts w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ManyCourtsForTheCity
