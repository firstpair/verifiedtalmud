import VerifiedTalmud.Catalog
/-! 70b:6–8. Let the half taken twice make the whole. The judges of the exile award the whole; Rava awards half. Ravina, who questions him, is not linked. -/
namespace Talmud.JudgesOfTheExileOnHalf
open Catalog

def paragraph6 : List String := ["שלח", "רב", "הונא", "בר", "אבין", "המפקיד", "אצל", "חבירו", "בשטר", "ואמר", "לו", "החזרתיו", "לך", "נאמן", "ושטר", "כיס", "היוצא", "על", "היתומין", "נשבע", "וגובה", "כולו"]
def paragraph7 : List String := ["תרתי", "שאני", "התם", "דאם", "איתא", "דפרעיה", "מימר", "הוה", "אמר"]
def paragraph8 : List String := ["רבא", "אמר", "הלכתא", "נשבע", "וגובה", "מחצה", "אמר", "מר", "זוטרא", "הלכתא", "כדייני", "גולה", "א\"ל", "רבינא", "למר", "זוטרא", "הא", "אמר", "רבא", "נשבע", "וגובה", "מחצה", "אמר", "ליה", "אנן", "דדייני", "גולה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev zutraAward (followsExileJudges : Bool) (whole : Nat) : Nat := if followsExileJudges then whole else whole / 2

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-avin» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "אבין"]) else
  if p = «rava» then decide ((words.drop 31).take 2 = ["רבא", "אמר"]) else
  if p = «mar-zutra» then decide ((words.drop 38).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (h w : Nat) :
    (inPassage «rav-huna-b-avin» = true ∧
     inPassage «rava» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 19).take 3 = ["נשבע", "וגובה", "כולו"] ∧
     (words.drop 34).take 3 = ["נשבע", "וגובה", "מחצה"]) ∧
    (2 * h = w → h ≤ w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-huna-b-avin» = true ∧
     inPassage «rava» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 55).take 3 = ["אנן", "דדייני", "גולה"]) ∧
    (zutraAward true 100 = 100 ∧ zutraAward false 100 = 50) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgesOfTheExileOnHalf
