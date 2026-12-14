import VerifiedTalmud.Catalog
/-! 39b:2–4. The first flag marks that Gehenna already exists; the second that it is needed for Korah’s company. The baraita lists Torah, repentance, the Garden of Eden, Gehenna, the Throne of Glory, the Temple and the name of the Messiah. -/
namespace Talmud.GehennaCreatedBeforeTheWorld
open Catalog

def paragraph2 : List String := ["אמר", "ריש", "לקיש", "רמז", "לביקור", "חולין", "מן", "התורה", "מנין", "שנאמר", "(במדבר", "טז,", "כט)", "אם", "כמות", "כל", "האדם", "ימותון", "אלה", "ופקודת", "כל", "אדם", "וגו'", "מאי", "משמע", "אמר", "רבא", "אם", "כמות", "כל", "האדם", "ימותון", "אלה", "שהן", "חולים", "ומוטלים", "בעריסתן", "ובני", "אדם", "מבקרים", "אותן", "מה", "הבריות", "אומרים", "לא", "ה'", "שלחני", "לזה"]
def paragraph3 : List String := ["דרש", "רבא", "(במדבר", "טז,", "ל)", "אם", "בריאה", "יברא", "ה'", "אם", "בריאה", "גיהנם", "מוטב", "תהיה", "אם", "לאו", "יברא", "ה'"]
def paragraph4 : List String := ["איני", "והא", "תניא", "שבעה", "דברים", "נבראו", "קודם", "שנברא", "העולם", "אלו", "הן", "תורה", "ותשובה", "גן", "עדן", "וגיהנם", "כסא", "הכבוד", "ובית", "המקדש", "ושמו", "של", "משיח"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mustBeCreatedNow (alreadyCreated needed : Bool) := needed && !alreadyCreated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rava» then decide ((words.drop 48).take 2 = ["דרש", "רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 57).take 5 = ["אם", "בריאה", "גיהנם", "מוטב", "תהיה"]) ∧
    (mustBeCreatedNow a true = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (listed gehenna : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 69).take 6 = ["שבעה", "דברים", "נבראו", "קודם", "שנברא", "העולם"]) ∧
    (listed = 7 → gehenna = 1 → listed - gehenna = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GehennaCreatedBeforeTheWorld
