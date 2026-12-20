import VerifiedTalmud.Catalog
/-! 23a:9, 23a:16. In Abaye’s comparison, different coins can share the same currency while the two documents have different operative content. Vary the purpose while holding the physical tokens distinct. Rava’s alternative uses the recipient instead. Rabba asks the question for Rabbi Shimon ben Elazar. Compare deriving agency from the divorce analogy with conditioning it on personal receipt. The next side adopts the analogy, which matters precisely where personal receipt is unavailable. -/
namespace Talmud.CoinTypeAndAgency
open Catalog

def paragraph9 : List String := ["הכא", "נמי", "האי", "כספא", "לחוד", "והאי", "כספא", "לחוד", "טיבעא", "מיהא", "חד", "הוא"]
def paragraph16 : List String := ["בעי", "רבה"]
def context23ap7 : List String := ["אמר", "אביי", "לעולם", "שלא", "מדעתו", "ושאני", "כסף", "הואיל", "וקני", "ליה", "בעל", "כורחיה", "מקני", "ליה", "בעל", "כורחיה"]
def context23ap10 : List String := ["רבא", "אמר", "כסף", "קבלת", "רבו", "גרמה", "לו", "שטר", "קבלת", "אחרים", "גרמה", "לו:"]
def context23ap8 : List String := ["אי", "הכי", "שטר", "נמי", "האי", "שטרא", "לחוד", "והאי", "שטרא", "לחוד"]
def context23bp1 : List String := ["לר'", "שמעון", "בן", "אלעזר", "עבד", "כנעני", "מהו", "שיעשה", "שליח", "לקבל", "גיטו", "מיד", "רבו", "כיון", "דגמר", "לה", "לה", "מאשה", "כאשה"]
def context23bp2 : List String := ["או", "דילמא", "אשה", "דאיהי", "מצי", "מקבלת", "גיטה", "שליח", "נמי", "מצי", "משויא", "עבד", "דאיהו", "לא", "מקבל", "גיטיה", "שליח", "נמי", "לא", "מצי", "משוי", "בתר", "דבעיא", "הדר", "פשטא", "לה", "לה", "מאשה", "כאשה"]
def words : List String := paragraph9 ++ paragraph16

def sameKind (money samePurpose : Bool) := money || samePurpose
def canDelegate (analogy personally : Bool) := analogy || personally

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context23ap7.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context23ap10.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 2 = ["בעי", "רבה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((context23bp1.drop 1).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem medium (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context23ap8.drop 4).take 6 = ["האי", "שטרא", "לחוד", "והאי", "שטרא", "לחוד"] ∧
     (words.drop 2).take 10 = ["האי", "כספא", "לחוד", "והאי", "כספא", "לחוד", "טיבעא", "מיהא", "חד", "הוא"]) ∧
    (sameKind true p ≠ sameKind false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem receiving (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (context23bp1.drop 6).take 7 = ["מהו", "שיעשה", "שליח", "לקבל", "גיטו", "מיד", "רבו"] ∧
     (context23bp2.drop 21).take 8 = ["בתר", "דבעיא", "הדר", "פשטא", "לה", "לה", "מאשה", "כאשה"] ∧
     (words.drop 12).take 2 = ["בעי", "רבה"]) ∧
    (canDelegate true p ≠ canDelegate false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CoinTypeAndAgency
