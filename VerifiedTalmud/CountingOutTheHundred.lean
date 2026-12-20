import VerifiedTalmud.Catalog
/-! 8a:14–15, 8a:16, 8a:17, 8a:18–19. Contrast Rabbi Elazar’s open promise to complete the amount with identification of these particular coins. For a specified hundred the right of withdrawal disappears on delivery of precisely the hundredth dinar. A full set in the required metal can include the stated poor but replaceable coin. A missing unit or the wrong metal defeats this route to acceptance. Under the proposed explanatory reading, withdrawal in the identified set tracks its positive balance. This leaves the separate present-effect rule reported by Rav Huna from Rav available for an open conditional promise. The last objection allows the second clause to reveal the first by contrast. Rav Ashi instead singles out actual counting. For an unspecified amount it changes withdrawal precisely while the count is incomplete. -/
namespace Talmud.CountingOutTheHundred
open Catalog

def paragraph14 : List String := ["מיתיבי", "התקדשי", "לי", "במנה", "והיה", "מונה", "והולך", "ורצה", "אחד", "מהן", "לחזור", "אפילו", "בדינר", "האחרון", "הרשות", "בידו"]
def paragraph15 : List String := ["הכא", "במאי", "עסקינן", "דאמר", "במנה", "זו", "הא", "מדסיפא", "במנה", "זו", "רישא", "במנה", "סתם"]
def paragraph16 : List String := ["דקא", "תני", "סיפא", "אמר", "לה", "התקדשי", "לי", "במנה", "זו", "ונמצא", "מנה", "חסר", "דינר", "או", "דינר", "של", "נחשת", "אינה", "מקודשת", "דינר", "רע", "הרי", "זו", "מקודשת", "ויחליף"]
def paragraph17 : List String := ["לא", "רישא", "וסיפא", "דאמר", "במנה", "זו", "ופרושי", "קא", "מפרש", "רצה", "אחד", "מהן", "לחזור", "אפי'", "בדינר", "האחרון", "הרשות", "בידו", "כיצד", "כגון", "דאמר", "לה", "במנה", "זו"]
def paragraph18 : List String := ["והכי", "נמי", "מסתברא", "דאי", "ס\"ד", "רישא", "במנה", "סתם", "השתא", "במנה", "סתם", "לא", "הוו", "קידושי", "במנה", "זו", "מיבעיא"]
def paragraph19 : List String := ["אי", "משום", "הא", "לא", "איריא", "תנא", "סיפא", "לגלוי", "רישא", "שלא", "תאמר", "רישא", "במנה", "זו", "אבל", "במנה", "סתם", "הוו", "קידושין", "תנא", "סיפא", "במנה", "זו", "מכלל", "דרישא", "במנה", "סתם", "ואפילו", "הכי", "לא", "הוו", "קידושין"]
def context8ap12 : List String := ["אמר", "רבי", "אלעזר", "התקדשי", "לי", "במנה", "ונתן", "לה", "דינר", "הרי", "זו", "מקודשת", "וישלים", "מאי", "טעמא", "כיון", "דאמר", "לה", "מנה", "ויהב", "לה", "דינר", "כמאן", "דאמר", "לה", "על", "מנת", "דמי"]
def context8ap13 : List String := ["ואמר", "רב", "הונא", "אמר", "רב", "כל", "האומר", "ע\"מ", "כאומר", "מעכשיו", "דמי"]
def context8ap20 : List String := ["רב", "אשי", "אמר", "מונה", "והולך", "שאני", "דדעתה", "אכוליה"]
def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19

def mayWithdraw (identified counting : Bool) (paid : Nat) :=
  (identified || counting) = true ∧ paid < 100
def outstanding (paid : Nat) := 100 - paid
def accepted (full silver : Bool) := full && silver
def replaceCoin (full silver poor : Bool) := accepted full silver && poor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context8ap12.drop 0).take 3 = ["אמר", "רבי", "אלעזר"]) else
  if p = «rav-huna» then decide ((context8ap13.drop 0).take 3 = ["ואמר", "רב", "הונא"]) else
  if p = «rav» then decide ((context8ap13.drop 3).take 3 = ["אמר", "רב", "כל"]) else
  if p = «rav-ashi» then decide ((context8ap20.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem lastCoin (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (context8ap12.drop 6).take 7 = ["ונתן", "לה", "דינר", "הרי", "זו", "מקודשת", "וישלים"] ∧
     (words.drop 4).take 3 = ["והיה", "מונה", "והולך"] ∧
     (words.drop 11).take 5 = ["אפילו", "בדינר", "האחרון", "הרשות", "בידו"] ∧
     (words.drop 19).take 3 = ["דאמר", "במנה", "זו"]) ∧
    ((mayWithdraw true false n ∧ ¬ mayWithdraw true false (n+1)) ↔ n = 99) := by
  refine ⟨by decide, ?_⟩
  simp [mayWithdraw] <;> omega

theorem coinQuality (f s p : Bool) :
    ((words.drop 40).take 8 = ["חסר", "דינר", "או", "דינר", "של", "נחשת", "אינה", "מקודשת"] ∧
     (words.drop 48).take 6 = ["דינר", "רע", "הרי", "זו", "מקודשת", "ויחליף"]) ∧
    ((accepted f s = true ∧ replaceCoin f s p = false) ↔ f = true ∧ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> cases p <;> decide

theorem explanation (n : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (context8ap12.drop 6).take 7 = ["ונתן", "לה", "דינר", "הרי", "זו", "מקודשת", "וישלים"] ∧
     (words.drop 54).take 6 = ["לא", "רישא", "וסיפא", "דאמר", "במנה", "זו"] ∧
     (words.drop 63).take 9 = ["רצה", "אחד", "מהן", "לחזור", "אפי'", "בדינר", "האחרון", "הרשות", "בידו"]) ∧
    (mayWithdraw true false n ↔ 0 < outstanding n) := by
  refine ⟨by decide, ?_⟩
  simp [mayWithdraw, outstanding] <;> omega

theorem counting (n : Nat) :
    (inPassage «rav-ashi» = true ∧
     (context8ap20.drop 3).take 5 = ["מונה", "והולך", "שאני", "דדעתה", "אכוליה"] ∧
     (words.drop 86).take 9 = ["השתא", "במנה", "סתם", "לא", "הוו", "קידושי", "במנה", "זו", "מיבעיא"] ∧
     (words.drop 100).take 4 = ["תנא", "סיפא", "לגלוי", "רישא"] ∧
     (words.drop 120).take 7 = ["במנה", "סתם", "ואפילו", "הכי", "לא", "הוו", "קידושין"]) ∧
    ((mayWithdraw false true n ∧ ¬ mayWithdraw false false n) ↔ n < 100) := by
  refine ⟨by decide, ?_⟩
  simp [mayWithdraw]

end Talmud.CountingOutTheHundred
