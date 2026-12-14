import VerifiedTalmud.Catalog
/-! 21a:11–14. Code 1 stands for swords and 2 for arrows; 0 means nothing happened. Elijah, appearing as a courtier, suggests that the chest holds Abraham’s earth. The flags record that the earth was Abraham’s and that it was tried against the enemy. The earth that Naḥum of Gam Zu brought worked; the innkeepers’ own soil failed the test, and they were put to death. -/
namespace Talmud.EarthOfAbrahamAtTheEmperor
open Catalog

def paragraph11 : List String := ["ואמאי", "קרו", "ליה", "נחום", "איש", "גם", "זו", "דכל", "מילתא", "דהוה", "סלקא", "ליה", "אמר", "גם", "זו", "לטובה", "זימנא", "חדא", "בעו", "לשדורי", "ישראל", "דורון", "לבי", "קיסר", "אמרו", "מאן", "ייזיל", "ייזיל", "נחום", "איש", "גם", "זו", "דמלומד", "בניסין", "הוא", "שדרו", "בידיה", "מלא", "סיפטא", "דאבנים", "טובות", "ומרגליות", "אזל", "בת", "בההוא", "דירה", "בליליא", "קמו", "הנך", "דיוראי", "ושקלינהו", "לסיפטיה", "ומלונהו", "עפרא", "(למחר", "כי", "חזנהו", "אמר", "גם", "זו", "לטובה)"]
def paragraph12 : List String := ["כי", "מטא", "התם", "[שרינהו", "לסיפטא", "חזנהו", "דמלו", "עפרא]", "בעא", "מלכא", "למקטלינהו", "לכולהו", "אמר", "קא", "מחייכו", "בי", "יהודאי", "[אמר", "גם", "זו", "לטובה]", "אתא", "אליהו", "אדמי", "ליה", "כחד", "מינייהו", "א\"ל", "דלמא", "הא", "עפרא", "מעפרא", "דאברהם", "אבוהון", "הוא", "דכי", "הוה", "שדי", "עפרא", "הוו", "סייפיה", "גילי", "הוו", "גירי", "דכתיב", "(ישעיהו", "מא,", "ב)", "יתן", "כעפר", "חרבו", "כקש", "נדף", "קשתו"]
def paragraph13 : List String := ["הויא", "חדא", "מדינתא", "דלא", "מצו", "למיכבשה", "בדקו", "מיניה", "וכבשוה", "עיילו", "לבי", "גנזיה", "ומלוהו", "לסיפטיה", "אבנים", "טובות", "ומרגליות", "ושדרוהו", "ביקרא", "רבה"]
def paragraph14 : List String := ["כי", "אתו", "ביתו", "בההוא", "דיורא", "אמרו", "ליה", "מאי", "אייתית", "בהדך", "דעבדי", "לך", "יקרא", "כולי", "האי", "אמר", "להו", "מאי", "דשקלי", "מהכא", "אמטי", "להתם", "סתרו", "לדירייהו", "ואמטינהו", "לבי", "מלכא", "אמרו", "ליה", "האי", "עפרא", "דאייתי", "הכא", "מדידן", "הוא", "בדקוה", "ולא", "אשכחוה", "וקטלינהו", "להנך", "דיוראי:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev weaponFrom (abrahams isDust : Bool) : Nat := if abrahams then (if isDust then 1 else 2) else 0
abbrev conquers (abrahamsEarth tested : Bool) : Bool := abrahamsEarth && tested

def inPassage (p : Person) : Bool :=
  if p = «nahum-of-gamzo» then decide ((words.drop 27).take 5 = ["ייזיל", "נחום", "איש", "גם", "זו"]) else
  if p = «elijah» then decide ((words.drop 82).take 3 = ["אתא", "אליהו", "אדמי"]) else
  if p = «abraham» then decide ((words.drop 92).take 3 = ["מעפרא", "דאברהם", "אבוהון"]) else
  false

theorem textualCase  :
    (inPassage «nahum-of-gamzo» = true ∧
     inPassage «elijah» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 96).take 9 = ["דכי", "הוה", "שדי", "עפרא", "הוו", "סייפיה", "גילי", "הוו", "גירי"]) ∧
    (weaponFrom true true = 1 ∧ weaponFrom true false = 2 ∧ weaponFrom false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «nahum-of-gamzo» = true ∧
     inPassage «elijah» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 170).take 6 = ["בדקוה", "ולא", "אשכחוה", "וקטלינהו", "להנך", "דיוראי:"]) ∧
    (conquers true true = true ∧ conquers false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EarthOfAbrahamAtTheEmperor
