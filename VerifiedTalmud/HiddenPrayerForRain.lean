import VerifiedTalmud.Catalog
/-! 23b:9–10. The record stores whether each named sage assembled others to pray. Rav Huna and Rav Ḥisda are the pious of Babylonia; Rabbi Yona is the example from the Land of Israel. The first flag marks his statement that he was going to buy grain, the second his prayer in a secluded place. With both, his part stayed undisclosed. -/
namespace Talmud.HiddenPrayerForRain
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "רבי", "זריקא", "לרב", "ספרא", "תא", "חזי", "[מה]", "בין", "תקיפי", "דארעא", "דישראל", "לחסידי", "דבבל", "חסידי", "דבבל", "רב", "הונא", "ורב", "חסדא", "כי", "הוה", "מצטריך", "עלמא", "למיטרא", "אמרי", "ניכניף", "הדדי", "וניבעי", "רחמי", "אפשר", "דמירצי", "הקדוש", "ברוך", "הוא", "דייתי", "מיטרא"]
def paragraph10 : List String := ["תקיפי", "דארעא", "דישראל", "כגון", "ר'", "יונה", "אבוה", "דרבי", "מני", "כי", "הוה", "מצטריך", "עלמא", "למיטרא", "הוה", "עייל", "לביתיה", "ואמר", "להו", "הבו", "לי", "גואלקי", "ואיזיל", "ואייתי", "לי", "בזוזא", "עיבורא", "כי", "הוה", "נפיק", "לברא", "אזיל", "וקאי", "בדוכתא", "עמיקתא", "דכתיב", "(תהלים", "קל,", "א)", "ממעמקים", "קראתיך", "ה'", "וקאי", "בדוכתא", "צניעא", "ומכסי", "בשקא", "ובעי", "רחמי", "ואתי", "מיטרא", "כי", "הוה", "אתי", "לביתיה", "אמרי", "ליה", "אייתי", "מר", "עיבורא", "אמר", "להו", "אמינא", "הואיל", "ואתא", "מיטרא", "השתא", "רווח", "עלמא"]

def words : List String := paragraph9 ++ paragraph10
abbrev gathersOthers (p : Person) : Option Bool := if p = «rav-huna» then some true else if p = «rav-chisda» then some true else if p = «rabbi-yonah» then some false else none
abbrev disclosed (saidGrainErrand prayedInSeclusion : Bool) := !(saidGrainErrand && prayedInSeclusion)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((words.drop 2).take 4 = ["רבי", "זריקא", "לרב", "ספרא"]) else
  if p = «rav-safra» then decide ((words.drop 4).take 2 = ["לרב", "ספרא"]) else
  if p = «rav-huna» then decide ((words.drop 17).take 4 = ["רב", "הונא", "ורב", "חסדא"]) else
  if p = «rav-chisda» then decide ((words.drop 19).take 2 = ["ורב", "חסדא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 43).take 4 = ["יונה", "אבוה", "דרבי", "מני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 27).take 4 = ["ניכניף", "הדדי", "וניבעי", "רחמי"]) ∧
    (gathersOthers «rav-huna» = some true ∧ gathersOthers «rav-chisda» = some true ∧ gathersOthers «rabbi-yonah» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 80).take 9 = ["וקאי", "בדוכתא", "צניעא", "ומכסי", "בשקא", "ובעי", "רחמי", "ואתי", "מיטרא"]) ∧
    (disclosed true true = false ∧ disclosed false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HiddenPrayerForRain
