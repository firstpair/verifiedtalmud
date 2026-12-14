import VerifiedTalmud.Catalog
/-! 69b:9–10. Count each day and each night as one period. Take the four hundred parasangs of the report as a total and divide it into two equal parts. -/
namespace Talmud.FastAndTheCry
open Catalog

def paragraph9 : List String := ["אותיבו", "בתעניתא", "תלתא", "יומין", "ותלתא", "לילואתא", "מסרוהו", "ניהליהו", "נפק", "אתא", "כי", "גוריא", "דנורא", "מבית", "קדשי", "הקדשים", "אמר", "להו", "נביא", "לישראל", "היינו", "יצרא", "דעבודת", "כוכבים", "שנאמר", "(זכריה", "ה,", "ח)", "ויאמר", "זאת", "הרשעה"]
def paragraph10 : List String := ["בהדי", "דתפסוה", "ליה", "אשתמיט", "ביניתא", "ממזייא", "ורמא", "קלא", "ואזל", "קליה", "ארבע", "מאה", "פרסי", "אמרו", "היכי", "נעביד", "דילמא", "חס", "ושלום", "מרחמי", "עליה", "מן", "שמיא", "אמר", "להו", "נביא", "שדיוהו", "בדודא", "דאברא", "וחפיוהו", "לפומיה", "באברא", "דאברא", "משאב", "שאיב", "קלא", "שנאמר", "(זכריה", "ה,", "ח)", "ויאמר", "זאת", "הרשעה", "וישלך", "אותה", "אל", "תוך", "האיפה", "וישלך", "את", "אבן", "העופרת", "אל", "פיה"]

def words : List String := paragraph9 ++ paragraph10


theorem textualCase (d n : Nat) :
    ((words.drop 2).take 4 = ["תלתא", "יומין", "ותלתא", "לילואתא"]) ∧
    (d = 3 → n = 3 → d + n = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    ((words.drop 39).take 5 = ["ואזל", "קליה", "ארבע", "מאה", "פרסי"]) ∧
    (2*n = 400 → n = 200) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FastAndTheCry
