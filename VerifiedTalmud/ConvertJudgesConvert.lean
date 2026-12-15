import VerifiedTalmud.Catalog
/-! 102a:1–2. The first flag marks a convert whose mother is Jewish, the second a native-born litigant. “Over you” requires a born Jew only over born Jews, so a convert may judge a convert. “Called in Israel” requires both father and mother to be Jews from birth, so without a Jewish father he may not. -/
namespace Talmud.ConvertJudgesConvert
open Catalog

def paragraph1 : List String := ["גר", "דן", "את", "חבירו", "דבר", "תורה", "שנאמר", "(דברים", "יז,", "טו)", "שום", "תשים", "עליך", "מלך", "אשר", "יבחר", "ה'", "אלהיך", "בו", "מקרב", "אחיך", "תשים", "עליך", "מלך", "עליך", "הוא", "דבעינן", "מקרב", "אחיך", "אבל", "גר", "דן", "את", "חבירו", "גר"]
def paragraph2 : List String := ["ואם", "היתה", "אמו", "מישראל", "דן", "אפי'", "ישראל", "ולענין", "חליצה", "עד", "שיהא", "אביו", "ואמו", "מישראל", "שנאמר", "ונקרא", "שמו", "בישראל"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayJudge (motherJewish nativeLitigant : Bool) : Bool := motherJewish || !nativeLitigant
abbrev halitzaJudge (fatherJewish motherJewish : Bool) : Bool := fatherJewish && motherJewish

theorem textualCase (m : Bool) :
    ((words.drop 0).take 4 = ["גר", "דן", "את", "חבירו"]) ∧
    (mayJudge m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 44).take 5 = ["עד", "שיהא", "אביו", "ואמו", "מישראל"]) ∧
    (halitzaJudge false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ConvertJudgesConvert
