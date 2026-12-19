import VerifiedTalmud.Catalog
/-! 51b:13–17. Assume the original identification was known and later lost. With two surviving brothers the prescribed order requires the first release before the other brother acts. Keep that prospective rule separate from the stated outcome of an irregular completed marriage. Count two possible recipients per suitor. In the branch with one surviving brother on each side this gives the same count of releases. The continuation varies the surviving families, allowing marriage only after the preceding releases. -/
namespace Talmud.WhenTheSistersWereKnown
open Catalog

def paragraph13 : List String := ["ת\"ש", "מי", "שקידש", "אחת", "משתי", "אחיות", "ואינו", "יודע", "איזו", "קידש", "נותן", "גט", "לזו", "וגט", "לזו", "הכא", "במאי", "עסקינן", "כשהוכרו", "ולבסוף", "נתערבו", "דיקא", "נמי", "דקתני", "אינו", "יודע", "ולא", "קתני", "אינו", "ידוע"]
def paragraph14 : List String := ["אי", "הכי", "מאי", "למימרא", "סיפא", "איצטריכא", "ליה", "מת", "ולו", "אח", "אחד", "חולץ", "לשתיהן", "היו", "לו", "שנים", "אחד", "חולץ", "ואחד", "מייבם", "אם", "קדמו", "וכנסו", "אין", "מוציאין", "אותם", "מידם"]
def paragraph15 : List String := ["דוקא", "מיחליץ", "והדר", "יבומי", "אבל", "יבומי", "והדר", "מיחליץ", "לא", "דקא", "פגע", "באחות", "זקוקתו"]
def paragraph16 : List String := ["ת\"ש", "שנים", "שקדשו", "שתי", "אחיות", "זה", "אינו", "יודע", "איזו", "קידש", "וזה", "אינו", "יודע", "איזו", "קידש", "זה", "נותן", "שני", "גטין", "וזה", "נותן", "שני", "גטין", "ה\"נ", "שהוכרו", "ולבסוף", "נתערבו", "דיקא", "נמי", "דקתני", "אינו", "יודע", "ולא", "קתני", "אין", "ידוע", "שמע", "מינה"]
def paragraph17 : List String := ["אי", "הכי", "מאי", "למימרא", "סיפא", "איצטריכא", "ליה", "מת", "ולזה", "אח", "ולזה", "אח", "זה", "חולץ", "לשתיהן", "וזה", "חולץ", "לשתיהן", "לזה", "אחד", "ולזה", "שנים"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context52ap1 : List String := ["האחד", "חולץ", "לשתיהן", "והשנים", "אחד", "חולץ", "ואחד", "מיבם", "אם", "קדמו", "וכנסו", "אין", "מוציאין", "אותן", "מידם"]
def context52ap2 : List String := ["דוקא", "מיחלץ", "והדר", "יבומי", "אבל", "יבומי", "והדר", "מיחלץ", "לא", "דקא", "פגע", "ביבמה", "לשוק"]
def releases (suitors : Nat) := suitors * 2
def initialOrder (released otherBrother : Bool) := released && otherBrother

theorem textualCase (b : Bool) :
    ((words.drop 18).take 3 = ["כשהוכרו", "ולבסוף", "נתערבו"] ∧
     (words.drop 46).take 4 = ["אחד", "חולץ", "ואחד", "מייבם"] ∧
     (words.drop 57).take 4 = ["דוקא", "מיחליץ", "והדר", "יבומי"]) ∧
    (releases 1 = 2 ∧ initialOrder false b = false ∧ initialOrder true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Nat) :
    ((words.drop 85).take 8 = ["זה", "נותן", "שני", "גטין", "וזה", "נותן", "שני", "גטין"] ∧
     (words.drop 120).take 6 = ["זה", "חולץ", "לשתיהן", "וזה", "חולץ", "לשתיהן"] ∧
     (words.drop 126).take 4 = ["לזה", "אחד", "ולזה", "שנים"]) ∧
    (((context52ap1.drop 0).take 8 = ["האחד", "חולץ", "לשתיהן", "והשנים", "אחד", "חולץ", "ואחד", "מיבם"] ∧ (context52ap2.drop 0).take 4 = ["דוקא", "מיחלץ", "והדר", "יבומי"]) ∧ (releases 2 = 4 ∧ releases (n + 1) = releases n + 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold releases
  omega

end Talmud.WhenTheSistersWereKnown
