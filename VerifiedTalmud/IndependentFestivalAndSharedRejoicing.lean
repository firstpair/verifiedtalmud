import VerifiedTalmud.Catalog
/-! 48a:1–4. Count the three-word entries following the mnemonic. The separate observances do not remove the eighth day from the count for hallel and rejoicing. Restrict the comparison to the two boundary nights. Only the last follows a day of festival rejoicing. -/
namespace Talmud.IndependentFestivalAndSharedRejoicing
open Catalog

def paragraph1 : List String := ["רגל", "בפני", "עצמו", "לענין", "פז\"ר", "קש\"ב", "פייס", "בפני", "עצמו", "זמן", "בפני", "עצמו", "רגל", "בפני", "עצמו", "קרבן", "בפני", "עצמו", "שירה", "בפני", "עצמו", "ברכה", "בפני", "עצמו:"]
def paragraph2 : List String := ["מתני׳", "ההלל", "והשמחה", "שמונה", "כיצד", "מלמד", "שחייב", "אדם", "בהלל", "ובשמחה", "ובכבוד", "יום", "טוב", "האחרון", "של", "חג", "כשאר", "כל", "ימות", "החג:"]
def paragraph3 : List String := ["גמ׳", "מנה\"מ", "דת\"ר", "(דברים", "טז,", "טו)", "והיית", "אך", "שמח", "לרבות", "לילי", "יום", "טוב", "האחרון", "או", "אינו", "אלא", "יו\"ט", "הראשון", "כשהוא", "אומר", "אך", "חלק"]
def paragraph4 : List String := ["ומה", "ראית", "לרבות", "לילי", "יו\"ט", "האחרון", "ולהוציא", "לילי", "יו\"ט", "הראשון", "מרבה", "אני", "לילי", "יום", "טוב", "האחרון", "שיש", "שמחה", "לפניו", "ומוציא", "אני", "לילי", "יום", "טוב", "הראשון", "שאין", "שמחה", "לפניו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev distinctions := (paragraph1.drop 6).length / 3
abbrev joyNight (priorJoy : Bool) := priorJoy

theorem textualCase  :
    ((words.drop 6).take 6 = ["פייס", "בפני", "עצמו", "זמן", "בפני", "עצמו"] ∧
     (words.drop 18).take 6 = ["שירה", "בפני", "עצמו", "ברכה", "בפני", "עצמו:"] ∧
     (words.drop 25).take 3 = ["ההלל", "והשמחה", "שמונה"]) ∧
    (distinctions = 6 ∧ paragraph2[3]? = some "שמונה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 53).take 5 = ["לרבות", "לילי", "יום", "טוב", "האחרון"] ∧
     (words.drop 83).take 3 = ["שיש", "שמחה", "לפניו"] ∧
     (words.drop 92).take 3 = ["שאין", "שמחה", "לפניו:"]) ∧
    (joyNight true = true ∧ joyNight false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndependentFestivalAndSharedRejoicing
