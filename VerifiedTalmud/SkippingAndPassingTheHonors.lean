import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:9, 24a:16, 24a:17. Assume distinct passages in different prophets and the other reading conditions satisfied. Number passages by scroll order. Only one direction can qualify inside the Twelve and neither qualifies outside. For Rav Pappa’s honor and Rabba bar Shimi’s prevention of quarrels, first test the objection excluding the child from both rationales. In the paid case accounting for a parent or teacher changes either prediction. Allow the father or teacher to have an interest under either explanation. Once represented, the original distinction over unpaid service remains. The answer for quarrels continues across the page. -/
namespace Talmud.SkippingAndPassingTheHonors
open Catalog

def paragraph9 : List String := ["תניא", "אידך", "אין", "מדלגין", "מנביא", "לנביא", "ובנביא", "של", "שנים", "עשר", "מדלג", "ובלבד", "שלא", "ידלג", "מסוף", "הספר", "לתחילתו:"]
def paragraph16 : List String := ["תנן", "ואם", "היה", "קטן", "אביו", "או", "רבו", "עוברין", "על", "ידו", "אי", "אמרת", "משום", "נצויי", "קטן", "בר", "נצויי", "הוא"]
def paragraph17 : List String := ["אלא", "מאי", "משום", "כבוד", "קטן", "בר", "כבוד", "הוא", "אלא", "איכא", "כבוד", "אביו", "וכבוד", "רבו"]
def context24ap14 : List String := ["גמ׳", "מ\"ט", "רב", "פפא", "אמר", "משום", "כבוד", "רבה", "בר", "שימי", "אמר", "משום", "דאתי", "לאינצויי"]
def context24ap15 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דעביד", "בחנם"]
def context24bp1 : List String := ["הכא", "נמי", "איכא", "נצויי", "אביו", "ונצויי", "רבו:"]
def words : List String := paragraph9 ++ paragraph16 ++ paragraph17

def crossProphets (twelve : Bool) (a b : Nat) := twelve = true ∧ a < b
def recipient (minor represented : Bool) := !minor || represented
def reason (honor paid minor represented : Bool) :=
  (honor || paid) && recipient minor represented

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context24ap14.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rabbah-b-shimi» then decide ((context24ap14.drop 7).take 3 = ["רבה", "בר", "שימי"]) else
  false

theorem direction (a b : Nat) :
    ((words.drop 2).take 9 = ["אין", "מדלגין", "מנביא", "לנביא", "ובנביא", "של", "שנים", "עשר", "מדלג"] ∧
     (words.drop 11).take 6 = ["ובלבד", "שלא", "ידלג", "מסוף", "הספר", "לתחילתו:"]) ∧
    ((crossProphets true a b ↔ ¬ crossProphets true b a ∧ a ≠ b) ∧ ¬ crossProphets false a b) := by
  refine ⟨by decide, ?_⟩
  simp [crossProphets] <;> omega

theorem minor (h r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbah-b-shimi» = true ∧
     (context24ap15.drop 2).take 4 = ["איכא", "בינייהו", "דעביד", "בחנם"] ∧
     (words.drop 18).take 9 = ["ואם", "היה", "קטן", "אביו", "או", "רבו", "עוברין", "על", "ידו"] ∧
     (words.drop 31).take 4 = ["קטן", "בר", "נצויי", "הוא"]) ∧
    (reason h true true r ≠ reason h true true false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem representative (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbah-b-shimi» = true ∧
     (context24ap15.drop 2).take 4 = ["איכא", "בינייהו", "דעביד", "בחנם"] ∧
     (context24bp1.drop 0).take 7 = ["הכא", "נמי", "איכא", "נצויי", "אביו", "ונצויי", "רבו:"] ∧
     (words.drop 39).take 10 = ["קטן", "בר", "כבוד", "הוא", "אלא", "איכא", "כבוד", "אביו", "וכבוד", "רבו"]) ∧
    (reason true p true true ≠ reason false p true true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SkippingAndPassingTheHonors
