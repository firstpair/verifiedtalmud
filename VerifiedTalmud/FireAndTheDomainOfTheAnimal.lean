import VerifiedTalmud.Catalog
/-! 23a:1, 23a:11. Rava reports Abaye’s question about concealed objects. If another yard was initially blocked, the independent later collapse of the barrier leaves the original reach unchanged. Consider only direct attribution. The proposed inference assumes eating on the cake owner’s heap requires the victim’s domain. If the mouth were a separate domain of the animal’s owner, that requirement would fail. -/
namespace Talmud.FireAndTheDomainOfTheAnimal
open Catalog

def paragraph1 : List String := ["בנזקי", "ממונו", "וסיים", "בנזקי", "גופו", "לומר", "לך", "אשו", "משום", "חציו"]
def paragraph11 : List String := ["תפשוט", "דפי", "פרה"]
def context23ap2 : List String := ["אמר", "רבא", "קשיא", "ליה", "לאביי", "למ\"ד", "אשו", "משום", "חציו", "טמון", "באש", "דפטר", "רחמנא", "היכי", "משכחת", "לה"]
def context22bp10 : List String := ["אמר", "רבא", "קרא", "ומתניתא", "מסייע", "ליה", "לרבי", "יוחנן", "קרא", "דכתיב", "(שמות", "כב,", "ה)", "כי", "תצא", "אש", "תצא", "מעצמה", "ישלם", "המבעיר", "את", "הבערה", "ש\"מ", "אשו", "משום", "חציו"]
def context23ap3 : List String := ["וניחא", "ליה", "כגון", "שנפלה", "דליקה", "לאותו", "חצר", "ונפלה", "גדר", "שלא", "מחמת", "דליקה", "והלכה", "והדליקה", "והזיקה", "בחצר", "אחרת", "דהתם", "כלו", "ליה", "חציו"]
def context23ap10 : List String := ["דאכלה", "היכא", "אילימא", "דאכלה", "בגדיש", "דעלמא", "הא", "בעינן", "(שמות", "כב,", "ד)", "וביער", "בשדה", "אחר", "וליכא", "לא", "צריכא", "דאכלה", "בגדיש", "דבעל", "חררה"]
def context23bp1 : List String := ["כחצר", "הניזק", "דמי", "דאי", "כחצר", "המזיק", "דמי", "לימא", "ליה", "מאי", "בעי", "רפתך", "בפומא", "דכלבאי"]
def words : List String := paragraph1 ++ paragraph11

def directReach (blocked _laterBreach : Bool) := !blocked
def eatingInVictimsDomain (ownersHeap separateMouth : Bool) := ownersHeap && !separateMouth

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context23ap2.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((context23ap2.drop 4).take 1 = ["לאביי"]) else
  false

theorem limit (blocked : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (context22bp10.drop 2).take 6 = ["קרא", "ומתניתא", "מסייע", "ליה", "לרבי", "יוחנן"] ∧
     (context23ap3.drop 17).take 4 = ["דהתם", "כלו", "ליה", "חציו"] ∧
     (words.drop 0).take 10 = ["בנזקי", "ממונו", "וסיים", "בנזקי", "גופו", "לומר", "לך", "אשו", "משום", "חציו"]) ∧
    (directReach blocked true = directReach blocked false ∧ directReach true true = false ∧ directReach false false = true) := by
  refine ⟨by decide, ?_⟩
  cases blocked <;> decide

theorem mouth (separateSpace : Bool) :
    ((context23ap10.drop 15).take 6 = ["לא", "צריכא", "דאכלה", "בגדיש", "דבעל", "חררה"] ∧
     (context23bp1.drop 0).take 3 = ["כחצר", "הניזק", "דמי"] ∧
     (words.drop 10).take 3 = ["תפשוט", "דפי", "פרה"]) ∧
    ((eatingInVictimsDomain true separateSpace = true ↔ separateSpace = false) ∧ eatingInVictimsDomain false separateSpace = false) := by
  refine ⟨by decide, ?_⟩
  cases separateSpace <;> decide

end Talmud.FireAndTheDomainOfTheAnimal
