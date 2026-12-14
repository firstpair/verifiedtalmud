import VerifiedTalmud.Catalog
/-! 25b:14–15. A true flag records that the answer was withheld until they suffered, as in the parable of the servant. Each flag records that the thing mentioned in the prayer came as soon as it was said. -/
namespace Talmud.RainAfterSunset
open Catalog

def paragraph14 : List String := ["שוב", "שמואל", "הקטן", "גזר", "תעניתא", "וירדו", "להם", "גשמים", "לאחר", "שקיעת", "החמה", "כסבורים", "העם", "לומר", "שבחו", "של", "צבור", "הוא", "אמר", "להם", "שמואל", "לא", "שבח", "של", "צבור", "הוא", "אלא", "אמשול", "לכם", "משל", "למה", "הדבר", "דומה", "לעבד", "שמבקש", "פרס", "מרבו", "ואמר", "להם", "המתינו", "לו", "עד", "שיתמקמק", "ויצטער", "ואחר", "כך", "תנו", "לו"]
def paragraph15 : List String := ["ולשמואל", "הקטן", "שבחו", "של", "צבור", "היכי", "דמי", "אמר", "משיב", "הרוח", "ונשב", "זיקא", "אמר", "מוריד", "הגשם", "ואתא", "מיטרא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev creditToCommunity (madeToWait : Bool) := !madeToWait
abbrev praiseCase (windAtOnce rainAtOnce : Bool) := windAtOnce && rainAtOnce

def inPassage (p : Person) : Bool :=
  if p = «shmuel-the-little» then decide ((words.drop 1).take 2 = ["שמואל", "הקטן"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shmuel-the-little» = true ∧
     (words.drop 21).take 5 = ["לא", "שבח", "של", "צבור", "הוא"]) ∧
    (creditToCommunity true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (w r : Bool) :
    (inPassage «shmuel-the-little» = true ∧
     (words.drop 55).take 9 = ["אמר", "משיב", "הרוח", "ונשב", "זיקא", "אמר", "מוריד", "הגשם", "ואתא"]) ∧
    (praiseCase w r = true ↔ w = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.RainAfterSunset
