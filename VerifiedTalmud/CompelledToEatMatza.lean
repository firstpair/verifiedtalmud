import VerifiedTalmud.Catalog
/-! 28a:16–17. The flags mark that he ate, that he was sane, and that he intended the mitzva. One compelled to eat matza fulfils his obligation even without intent. Rava infers that one who blows for music, without intent, fulfils the obligation. Rav Ashi says the compulsion was by Persians, not by a demon that makes him insane. -/
namespace Talmud.CompelledToEatMatza
open Catalog

def paragraph16 : List String := ["שלחו", "ליה", "לאבוה", "דשמואל", "כפאו", "ואכל", "מצה", "יצא", "כפאו", "מאן", "אילימא", "כפאו", "שד", "והתניא", "עתים", "חלים", "עתים", "שוטה", "כשהוא", "חלים", "הרי", "הוא", "כפקח", "לכל", "דבריו", "כשהוא", "שוטה", "הרי", "הוא", "כשוטה", "לכל", "דבריו"]
def paragraph17 : List String := ["אמר", "רב", "אשי", "שכפאוהו", "פרסיים", "אמר", "רבא", "זאת", "אומרת", "התוקע", "לשיר", "יצא"]

def words : List String := paragraph16 ++ paragraph17
abbrev fulfilled (ate sane intended : Bool) : Bool := ate && sane

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 2).take 2 = ["לאבוה", "דשמואל"]) else
  if p = «rav-ashi» then decide ((words.drop 32).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rava» then decide ((words.drop 37).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["כפאו", "ואכל", "מצה", "יצא"]) ∧
    (fulfilled true true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 5 = ["זאת", "אומרת", "התוקע", "לשיר", "יצא"]) ∧
    (fulfilled true true false = true ∧ fulfilled true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompelledToEatMatza
