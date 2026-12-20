import VerifiedTalmud.Catalog
/-! 23b:4–5, 23b:6–7, 23b:8, 23b:9, 23b:10–12, 23b:13–15. Count distinct brothers in that family for the ordered assignments of one to release and another to marry. A single brother cannot fill both distinct positions. Use the answer that identity was initially known and confusion came later. Under that chronology, final uncertainty implies both original knowledge and a later change. With no outside family claim, consider the unfavorable assignment in which the intended bride is the sister of the actual widow. First release the actual widow through another brother. Require both men to have known their brides at the time of betrothal and later to have lost that identification in one mix-up. A shared later event alone is insufficient. A prospective bride could be the other family’s widow. Assume the first family has settled its sister obstacle. Certainty under both possible assignments depends exactly on release from the second family. In the two-family comparison each sister can be the intended man’s own widow. For safety across both assignments, also test the adverse possibility, where release of the actual widow and of the intended bride by the other family are both needed. -/
namespace Talmud.TwoUncertainBetrothals
open Catalog

def paragraph4 : List String := ["לזה", "אחד", "ולזה", "שנים", "היחיד", "חולץ", "לשתיהן", "והשנים", "אחד", "חולץ", "ואחד", "מייבם", "קדמו", "וכנסו", "אין", "מוציאין", "מידם", "לזה", "שנים", "ולזה", "שנים", "אחיו", "של", "זה", "חולץ", "לאחת", "ואחיו", "של", "זה", "חולץ", "לאחת", "אחיו", "של", "זה", "מייבם", "חלוצתו", "של", "זה", "ואחיו", "של", "זה", "מייבם", "חלוצתו", "של", "זה"]
def paragraph5 : List String := ["קדמו", "שנים", "וחלצו", "לא", "ייבמו", "השנים", "אלא", "אחד", "חולץ", "ואחד", "מייבם", "קדמו", "וכנסו", "אין", "מוציאין", "מידם:"]
def paragraph6 : List String := ["גמ׳", "שמע", "מינה", "קדושין", "שאין", "מסורין", "לביאה", "הוו", "קדושין"]
def paragraph7 : List String := ["הכא", "במאי", "עסקינן", "כשהוכרו", "ולבסוף", "נתערבו", "דיקא", "נמי", "דקתני", "ואינו", "יודע", "ולא", "קתני", "ואינו", "ידוע", "ש\"מ"]
def paragraph8 : List String := ["מאי", "קמ\"ל", "סיפא", "איצטריכא", "ליה", "מת", "ולו", "אח", "אחד", "חולץ", "לשתיהן", "היו", "לו", "שנים", "אחד", "חולץ", "ואחד", "מייבם", "דוקא", "מיחלץ", "והדר", "יבומי", "אבל", "יבומי", "ברישא", "לא", "דקא", "פגע", "באחות", "זקוקתו:"]
def paragraph9 : List String := ["שנים", "שקדשו", "שתי", "אחיות", "וכו':", "שמע", "מינה", "קדושין", "שאין", "מסורין", "לביאה", "הוו", "קדושין", "הכא", "נמי", "כשהוכרו", "ולבסוף", "נתערבו", "דיקא", "נמי", "דקתני", "ואין", "יודע", "ולא", "קתני", "ואין", "ידוע", "ש\"מ"]
def paragraph10 : List String := ["ומאי", "קמ\"ל", "סיפא", "איצטריכא", "ליה", "מתו", "לזה", "אחד", "ולזה", "שנים", "היחיד", "חולץ", "לשתיהן", "והשנים", "אחד", "חולץ", "ואחד", "מייבם"]
def paragraph11 : List String := ["פשיטא", "היינו", "רישא", "מהו", "דתימא", "ליגזור", "תרי", "אטו", "חד", "קמ\"ל"]
def paragraph12 : List String := ["ודוקא", "מיחלץ", "והדר", "יבומי", "אבל", "יבומי", "ברישא", "לא", "דקא", "פגע", "ביבמה", "לשוק:"]
def paragraph13 : List String := ["לזה", "שנים", "ולזה", "שנים", "וכו':", "הא", "תו", "למה", "לי", "היינו", "הך", "מהו", "דתימא", "ליגזור", "דלמא", "מייבם", "בלא", "חליצה", "קמ\"ל"]
def paragraph14 : List String := ["מ\"ש", "מהא", "דתנן", "ארבעה", "אחין", "שנים", "מהן", "נשואין", "שתי", "אחיות", "ומתו", "הנשואין", "את", "האחיות", "הרי", "אלו", "חולצות", "ולא", "מתייבמות"]
def paragraph15 : List String := ["הכי", "השתא"]
def context23bp3 : List String := ["שנים", "שקדשו", "שתי", "אחיות", "זה", "אינו", "יודע", "אי", "זו", "קידש", "וזה", "אינו", "יודע", "איזו", "קידש", "זה", "נותן", "שני", "גיטין", "וזה", "נותן", "שני", "גיטין", "מתו", "לזה", "אח", "ולזה", "אח", "זה", "חולץ", "לשתיהן", "וזה", "חולץ", "לשתיהן"]
def context24ap1 : List String := ["התם", "אי", "למ\"ד", "יש", "זיקה", "יש", "זיקה", "ואי", "למ\"ד", "אסור", "לבטל", "מצות", "יבמין", "אסור", "לבטל", "מצות", "יבמין", "הכא", "כל", "חד", "וחד", "אימור", "דידיה", "קא", "מתרמיא", "ליה:"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def mayProceed (own sisterReleased otherReleased : Bool) :=
  if own then true else sisterReleased && otherReleased
def certain (sisterReleased otherReleased : Bool) :=
  mayProceed true sisterReleased otherReleased && mayProceed false sisterReleased otherReleased
def laterUnknown (known confused : Bool) := known && confused

theorem allocatingTheBrothers (a b n : Nat) :
    ((context23bp3.drop 15).take 8 = ["זה", "נותן", "שני", "גיטין", "וזה", "נותן", "שני", "גיטין"] ∧
     (words.drop 7).take 5 = ["והשנים", "אחד", "חולץ", "ואחד", "מייבם"] ∧
     (words.drop 48).take 8 = ["לא", "ייבמו", "השנים", "אלא", "אחד", "חולץ", "ואחד", "מייבם"]) ∧
    (a < n → b < n → a ≠ b → 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem whenDidUncertaintyBegin (k c : Bool) :
    ((words.drop 64).take 4 = ["קדושין", "שאין", "מסורין", "לביאה"] ∧
     (words.drop 73).take 3 = ["כשהוכרו", "ולבסוף", "נתערבו"]) ∧
    (laterUnknown k c = true ↔ k = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases c <;> decide

theorem firstRelease (s : Bool) :
    ((words.drop 104).take 4 = ["דוקא", "מיחלץ", "והדר", "יבומי"]) ∧
    (certain s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem parallelLanguage (a b mix : Bool) :
    ((words.drop 137).take 6 = ["ואין", "יודע", "ולא", "קתני", "ואין", "ידוע"]) ∧
    ((laterUnknown a mix && laterUnknown b mix) = true ↔ a = true ∧ b = true ∧ mix = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases mix <;> decide

theorem otherFamily (released : Bool) :
    ((words.drop 154).take 3 = ["היחיד", "חולץ", "לשתיהן"] ∧
     (words.drop 167).take 4 = ["ליגזור", "תרי", "אטו", "חד"] ∧
     (words.drop 180).take 4 = ["דקא", "פגע", "ביבמה", "לשוק:"]) ∧
    (certain true released = true ↔ released = true) := by
  refine ⟨by decide, ?_⟩
  cases released <;> decide

theorem bothAssignments (s o : Bool) :
    ((context24ap1.drop 17).take 9 = ["הכא", "כל", "חד", "וחד", "אימור", "דידיה", "קא", "מתרמיא", "ליה:"] ∧
     (words.drop 198).take 4 = ["דלמא", "מייבם", "בלא", "חליצה"] ∧
     (words.drop 206).take 2 = ["ארבעה", "אחין"] ∧
     (words.drop 222).take 2 = ["הכי", "השתא"]) ∧
    (certain s o = true ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.TwoUncertainBetrothals
