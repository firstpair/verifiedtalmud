import VerifiedTalmud.Catalog
/-! 31b:7–8. Let n count the rulings of Rabban Shimon ben Gamliel in the Mishnah and e the three listed exceptions. The first flag records his statement that he has no witnesses or proof, the second evidence he could not have known of. This is the report of Rav Shmuel bar Yehuda. -/
namespace Talmud.ThreeExceptionsAndLateProof
open Catalog

def paragraph7 : List String := ["וכי", "תימא", "כולה", "רשב\"ג", "ופרושי", "קא", "מפרש", "מאי", "עד", "שיסתתם", "טענותיו", "עד", "שיאמר", "קרבו", "פלוני", "ופלוני", "והעידוני", "והא", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "כל", "מקום", "ששנה", "רבן", "שמעון", "בן", "גמליאל", "במשנתינו", "הלכה", "כמותו", "חוץ", "מערב", "וצידן", "וראיה", "אחרונה"]
def paragraph8 : List String := ["אלא", "כי", "אתא", "רב", "שמואל", "בר", "יהודה", "א\"ר", "יוחנן", "לעולם", "מביא", "ראיה", "וסותר", "עד", "שיסתתם", "טענותיו", "ויאמרו", "לו", "הבא", "עדים", "ואומר", "אין", "לי", "עדים", "הבא", "ראיה", "ואומר", "אין", "לי", "ראיה", "אבל", "באו", "עדים", "ממדינת", "הים", "או", "שהיתה", "דיסקיא", "של", "אביו", "מופקדת", "ביד", "אחר", "הרי", "זה", "מביא", "ראיה", "וסותר"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayReopen (saidNone fromAbroad : Bool) := !saidNone || fromAbroad

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 19).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 28).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 44).take 3 = ["שמואל", "בר", "יהודה"]) else
  false

theorem textualCase (n e : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 35).take 5 = ["חוץ", "מערב", "וצידן", "וראיה", "אחרונה"]) ∧
    (e = 3 → e ≤ n → (n - e) + e = n ∧ n - e < n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 58).take 6 = ["הבא", "עדים", "ואומר", "אין", "לי", "עדים"] ∧
     (words.drop 70).take 5 = ["אבל", "באו", "עדים", "ממדינת", "הים"]) ∧
    (mayReopen s true = true ∧ (mayReopen s false = true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeExceptionsAndLateProof
