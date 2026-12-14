import VerifiedTalmud.Catalog
/-! 88a:1–4. The flags mark one who struck the stray to drive it on and an animal. The next paragraph limits Rabba’s ruling to animals that were driven farther off, so a jug falls outside it. The flags mark taking the jug to measure for others without the father’s knowledge and the view that such a borrower is a robber. Only on that view does returning it to the child leave him liable. -/
namespace Talmud.StorekeeperBorrowsTheJug
open Catalog

def paragraph1 : List String := ["כגון", "שנטלה", "למוד", "בה", "וכדרבה", "דאמר", "רבה", "הכישה", "נתחייב", "בה"]
def paragraph2 : List String := ["אימור", "דאמר", "רבה", "בבעלי", "חיים", "דאנקטינהו", "ניגרא", "ברייתא", "כי", "האי", "גונא", "מי", "אמר"]
def paragraph3 : List String := ["אלא", "אמר", "רבא", "אני", "וארי", "שבחבורה", "תרגימנוה", "ומנו", "ר'", "זירא", "הכא", "במאי", "עסקינן", "כגון", "שנטלה", "למוד", "בה", "לאחרים"]
def paragraph4 : List String := ["ובשואל", "שלא", "מדעת", "קא", "מיפלגי", "מר", "סבר", "שואל", "הוי", "ומר", "סבר", "גזלן", "הוי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev rabbaLiable (struck animal : Bool) := struck && animal
abbrev stillLiable (withoutKnowledge robberView : Bool) := withoutKnowledge && robberView

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 2 = ["דאמר", "רבה"]) else
  if p = «rava» then decide ((words.drop 23).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «rav-zera» then decide ((words.drop 30).take 3 = ["ומנו", "ר'", "זירא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 4).take 6 = ["וכדרבה", "דאמר", "רבה", "הכישה", "נתחייב", "בה"]) ∧
    (rabbaLiable s false = false ∧ rabbaLiable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 41).take 13 = ["ובשואל", "שלא", "מדעת", "קא", "מיפלגי", "מר", "סבר", "שואל", "הוי", "ומר", "סבר", "גזלן", "הוי"]) ∧
    (stillLiable true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.StorekeeperBorrowsTheJug
