import VerifiedTalmud.Catalog
/-! 109a:1–3. The first flag marks that they took the jewels, the second that they filled it with earth. The first flag marks that they threw the earth, the second the miracle; the province was conquered. -/
namespace Talmud.DustThatConqueredTheProvince
open Catalog

def paragraph1 : List String := ["מאן", "נשדר", "נשדר", "בהדי", "נחום", "איש", "גם", "זו", "דמלומד", "בנסים", "הוא"]
def paragraph2 : List String := ["כי", "מטא", "לההוא", "דיורא", "בעא", "למיבת", "אמרי", "ליה", "מאי", "איכא", "בהדך", "אמר", "להו", "קא", "מובילנא", "כרגא", "לקיסר", "קמו", "בליליא", "שרינהו", "לסיפטיה", "ושקלו", "כל", "דהוה", "גביה", "ומלנהו", "עפרא", "כי", "מטא", "להתם", "אישתכח", "עפרא", "אמר", "אחוכי", "קא", "מחייכי", "בי", "יהודאי", "אפקוהו", "למקטליה", "אמר", "גם", "זו", "לטובה", "אתא", "אליהו", "ואידמי", "להו", "כחד", "מינייהו", "אמר", "להו", "דילמא", "האי", "עפרא", "מעפרא", "דאברהם", "אבינו", "הוא", "דהוה", "שדי", "עפרא", "הוו", "חרבי", "גילי", "הוו", "גירי", "בדוק", "ואשכחו", "הכי"]
def paragraph3 : List String := ["הוה", "מחוזא", "דלא", "הוו", "קא", "יכלי", "ליה", "למיכבשיה", "שדו", "מההוא", "עפרא", "עליה", "וכבשוה", "עיילוהו", "לבי", "גנזא", "אמרי", "שקול", "דניחא", "לך", "מלייה", "לסיפטא", "דהבא", "כי", "הדר", "אתא", "אמרו", "ליה", "הנך", "דיורי", "מאי", "אמטית", "לבי", "מלכא", "אמר", "להו", "מאי", "דשקלי", "מהכא", "אמטאי", "להתם", "שקלי", "אינהו", "אמטו", "להתם", "קטלינהו", "להנך", "דיורי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev chestFullOfDust (robbed refilled : Bool) := robbed && refilled
abbrev conquered (dustThrown miracle : Bool) := dustThrown && miracle

def inPassage (p : Person) : Bool :=
  if p = «nahum-of-gamzo» then decide ((words.drop 4).take 4 = ["נחום", "איש", "גם", "זו"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «nahum-of-gamzo» = true ∧
     (words.drop 36).take 2 = ["ומלנהו", "עפרא"]) ∧
    (chestFullOfDust true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «nahum-of-gamzo» = true ∧
     (words.drop 89).take 5 = ["שדו", "מההוא", "עפרא", "עליה", "וכבשוה"]) ∧
    (conquered true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DustThatConqueredTheProvince
