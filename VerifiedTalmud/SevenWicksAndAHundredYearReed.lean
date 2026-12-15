import VerifiedTalmud.Catalog
/-! 28b:5–7. The first version makes seven wicks of alfalfa, the other version seven wicks of wax; together fourteen. The remedy calls for an old reed a hundred years old; a younger one does not qualify. -/
namespace Talmud.SevenWicksAndAHundredYearReed
open Catalog

def paragraph5 : List String := ["ואי", "לא", "לייתי", "תרבא", "דחיפושתא", "גמלניתא", "וליפשר", "ולישדי", "ביה", "ואי", "לא", "למלייה", "לאודניה", "מישחא", "וליעבד", "שב", "פתילתא", "דאספסתא", "וליתי", "שופתא", "דתומא", "וליתוב", "ברקא", "בחד", "רישא", "וליתלי", "בהו", "נורא", "ואידך", "רישא", "מותבא", "באודנא", "וליתוב", "אודניה", "להדא", "נורא", "ויזדהר", "מזיקא", "ונישקול", "חדא", "וננח", "חדא"]
def paragraph6 : List String := ["לישנא", "אחרינא", "ואי", "לא", "לייתי", "שב", "פתילתא", "ביקרא", "ושייף", "ליה", "מישחא", "דאספסתא", "ונייתי", "חד", "רישא", "בנורא", "וחד", "רישא", "באודניה", "ונשקול", "חדא", "וננח", "חדא", "ויזדהר", "מזיקא"]
def paragraph7 : List String := ["ואי", "לא", "לייתי", "אודרא", "דנדא", "דלא", "משקיף", "וננח", "בה", "ולתלייה", "לאודניה", "להדי", "נורא", "ומיזדהר", "מזיקא", "ואי", "לא", "לייתי", "גובתא", "דקניא", "עתיקא", "בר", "מאה", "שנין", "ולימלחיה", "מילחא", "גללניתא", "ולקלי", "ולידבק", "וסימנך", "רטיבא", "ליבשתא", "ויבשתא", "לרטיבא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev wickCount (firstVersion secondVersion : Nat) : Nat := firstVersion + secondVersion
abbrev oldReed (age : Nat) : Bool := decide (100 ≤ age)

theorem textualCase (w : Nat) :
    ((words.drop 14).take 4 = ["וליעבד", "שב", "פתילתא", "דאספסתא"]) ∧
    (wickCount 7 7 = 14 ∧ wickCount 7 w = 7 + w) := by
  refine ⟨by decide, ?_⟩
  unfold wickCount
  omega

theorem consequence  :
    ((words.drop 85).take 6 = ["גובתא", "דקניא", "עתיקא", "בר", "מאה", "שנין"]) ∧
    (oldReed 100 = true ∧ oldReed 99 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenWicksAndAHundredYearReed
