import VerifiedTalmud.Catalog
/-! 71b:3–4. Rabbi Yoḥanan kept asking him to marry his daughter. The Mishna lists ten classes that came up from Babylonia with Ezra; priests and Levites are the two named here. -/
namespace Talmud.ZeiriCarriesRabbiYohanan
open Catalog

def paragraph3 : List String := ["זעירי", "הוה", "קא", "מישתמיט", "מיניה", "דר'", "יוחנן", "דהוה", "אמר", "ליה", "נסיב", "ברתי", "יומא", "חד", "הוו", "קאזלי", "באורחא", "מטו", "לעורקמא", "דמיא", "ארכביה", "לר'", "יוחנן", "אכתפיה", "וקא", "מעבר", "ליה", "א\"ל", "אורייתן", "כשרה", "בנתין", "לא", "כשרן", "מאי", "דעתיך"]
def paragraph4 : List String := ["אילימא", "מדתנן", "עשרה", "יוחסין", "עלו", "מבבל", "כהני", "לויי", "אטו", "כהני", "לויי", "וישראלי", "כולהו", "סליקו", "כי", "היכי", "דאישתיור", "מהני", "אישתיור", "נמי", "מהני", "אישתמיטתיה", "הא", "דאמר", "ר\"א", "לא", "עלה", "עזרא", "מבבל", "עד", "שעשאה", "כסולת", "נקייה", "ועלה"]

def words : List String := paragraph3 ++ paragraph4
abbrev evaded (p : Person) : Option Person := if p = «zeiri» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 0).take 1 = ["זעירי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «ezra» then decide ((words.drop 62).take 1 = ["עזרא"]) else
  false

theorem textualCase  :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 0).take 5 = ["זעירי", "הוה", "קא", "מישתמיט", "מיניה"]) ∧
    (evaded «zeiri» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Nat) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 37).take 4 = ["עשרה", "יוחסין", "עלו", "מבבל"]) ∧
    (t = 10 → t - 2 = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ZeiriCarriesRabbiYohanan
