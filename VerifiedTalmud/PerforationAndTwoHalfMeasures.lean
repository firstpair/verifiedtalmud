import VerifiedTalmud.Catalog
/-! 125a:11, 125a:20. Take the loose marrow example in the account of Rabbi Yoḥanan. For a carcass only the perforated bone exposes the full amount in the specified comparison. Count half olives. A uniform rule has the same two inputs both for direct overlying and for a third object forming a tent. No choice accepts the first and rejects the second without some further distinction. -/
namespace Talmud.PerforationAndTwoHalfMeasures
open Catalog

def paragraph11 : List String := ["נבלה", "אע\"ג", "דאיכא", "כזית", "ניקבה", "אין", "לא", "ניקבה", "לא"]
def paragraph20 : List String := ["אלא", "מאי", "חד", "שמא", "הוא", "אימא", "סיפא", "אבל"]
def context125ap16 : List String := ["אמר", "רבי", "בנימין", "בר", "גידל", "אמר", "ר'", "יוחנן", "הכא", "במאי", "עסקינן", "כגון", "דאיכא", "כזית", "מוח", "המתקשקש", "גבי", "מת", "טומאה", "בוקעת", "ועולה", "נבלה", "כיון", "דמתקשקש", "הוא", "ניקבה", "אין", "לא", "ניקבה", "לא"]
def context125ap17 : List String := ["א\"ר", "אבין", "ואיתימא", "ר'", "יוסי", "בר", "אבין", "אף", "אנן", "נמי", "תנינא", "הנוגע", "בכחצי", "זית", "ומאהיל", "על", "חצי", "זית", "או", "חצי", "זית", "מאהיל", "עליו", "טמא"]
def context125bp1 : List String := ["הנוגע", "בכחצי", "זית", "ודבר", "אחר", "מאהיל", "עליו", "ועל", "כחצי", "זית", "טהור"]
def words : List String := paragraph11 ++ paragraph20

def reaches (full pierced : Bool) := full && pierced
def combine (same separate roof : Bool) (left right : Nat) :=
  same && !(separate && roof) && decide (2 ≤ left + right)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context125ap16.drop 5).take 3 = ["אמר", "ר'", "יוחנן"]) else
  false

theorem sealed (f p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context125ap16.drop 13).take 3 = ["כזית", "מוח", "המתקשקש"] ∧
     (words.drop 0).take 9 = ["נבלה", "אע\"ג", "דאיכא", "כזית", "ניקבה", "אין", "לא", "ניקבה", "לא"]) ∧
    ((reaches f true ≠ reaches f false ↔ f = true) ∧ reaches true p = p) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem challenge (sameName distinguish : Bool) :
    ((context125ap17.drop 11).take 7 = ["הנוגע", "בכחצי", "זית", "ומאהיל", "על", "חצי", "זית"] ∧
     (context125bp1.drop 3).take 8 = ["ודבר", "אחר", "מאהיל", "עליו", "ועל", "כחצי", "זית", "טהור"] ∧
     (words.drop 11).take 6 = ["חד", "שמא", "הוא", "אימא", "סיפא", "אבל"]) ∧
    ((combine sameName distinguish false 1 1 = true ∧ combine sameName distinguish true 1 1 = false) ↔ sameName = true ∧ distinguish = true) := by
  refine ⟨by decide, ?_⟩
  cases sameName <;> cases distinguish <;> decide

end Talmud.PerforationAndTwoHalfMeasures
