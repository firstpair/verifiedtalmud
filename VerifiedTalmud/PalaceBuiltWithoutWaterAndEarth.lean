import VerifiedTalmud.Catalog
/-! 91a:3–4. The first flag says water and earth are at hand, the second that the palace was already built where there were none. Having built without materials, they can build whatever the first flag. Now that water and earth are at hand, all the more so they can build; so the One who formed man from nothing can restore him from dust. -/
namespace Talmud.PalaceBuiltWithoutWaterAndEarth
open Catalog

def paragraph3 : List String := ["א\"ל", "ההוא", "מינא", "לר'", "אמי", "אמריתו", "דשכבי", "חיי", "והא", "הוו", "עפרא", "ועפרא", "מי", "קא", "חיי", "א\"ל", "אמשול", "לך", "משל", "למה", "הדבר", "דומה", "למלך", "בשר", "ודם", "שאמר", "לעבדיו", "לכו", "ובנו", "לי", "פלטרין", "גדולים", "במקום", "שאין", "מים", "ועפר", "הלכו", "ובנו", "אותו", "לימים", "נפלו", "אמר", "להם", "חזרו", "ובנו", "אותו", "במקום", "שיש", "עפר", "ומים", "אמרו", "לו", "אין", "אנו", "יכולין"]
def paragraph4 : List String := ["כעס", "עליהם", "ואמר", "להן", "במקום", "שאין", "מים", "ועפר", "בניתם", "עכשיו", "שיש", "מים", "ועפר", "על", "אחת", "כמה", "וכמה", "ואם", "אי", "אתה", "מאמין", "צא", "לבקעה", "וראה", "עכבר", "שהיום", "חציו", "בשר", "וחציו", "אדמה", "למחר", "השריץ", "ונעשה", "כלו", "בשר", "שמא", "תאמר", "לזמן", "מרובה", "עלה", "להר", "וראה", "שהיום", "אין", "בו", "אלא", "חלזון", "אחד", "למחר", "ירדו", "גשמים", "ונתמלא", "כולו", "חלזונות"]

def words : List String := paragraph3 ++ paragraph4
abbrev canBuild (hasMaterials builtWithout : Bool) : Bool := builtWithout || hasMaterials

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 2 = ["לר'", "אמי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 59).take 5 = ["במקום", "שאין", "מים", "ועפר", "בניתם"]) ∧
    (canBuild h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 64).take 8 = ["עכשיו", "שיש", "מים", "ועפר", "על", "אחת", "כמה", "וכמה"]) ∧
    (canBuild true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PalaceBuiltWithoutWaterAndEarth
