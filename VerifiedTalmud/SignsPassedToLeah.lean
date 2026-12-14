import VerifiedTalmud.Catalog
/-! 123a:20–21. He had given Rachel signs, and Rachel passed them to Leah. A bride who was not Rachel would be detected only if she did not know them. The list by name has seventy less one. A twin born with Dinah fills the gap. The questioner, Abba Ḥalifa Karoya, has no catalog entry. -/
namespace Talmud.SignsPassedToLeah
open Catalog

def paragraph20 : List String := ["כי", "קא", "מעיילי", "לה", "ללאה", "סברה", "השתא", "מיכספא", "אחתאי", "מסרתינהו", "ניהלה", "והיינו", "דכתיב", "(בראשית", "כט,", "כה)", "ויהי", "בבקר", "והנה", "היא", "לאה", "מכלל", "דעד", "השתא", "לאו", "לאה", "היא", "אלא", "מתוך", "סימנים", "שמסר", "לה", "יעקב", "לרחל", "ומסרתה", "ללאה", "לא", "הוה", "ידע", "לה", "עד", "ההיא", "שעתא"]
def paragraph21 : List String := ["בעא", "מיניה", "אבא", "חליפא", "קרויא", "מר'", "חייא", "בר", "אבא", "בכללן", "אתה", "מוצא", "שבעים", "בפרטן", "אתה", "מוצא", "שבעים", "חסר", "אחד", "אמר", "ליה", "תאומה", "היתה", "עם", "דינה", "דכתיב", "(בראשית", "מו,", "טו)", "ואת", "דינה", "בתו", "אלא", "מעתה", "תאומה", "היתה", "עם", "בנימן", "דכתיב"]

def words : List String := paragraph20 ++ paragraph21
abbrev detected (brideIsRachel brideKnowsSigns : Bool) := !brideIsRachel && !brideKnowsSigns
abbrev tally (listed unnamedTwins : Nat) : Nat := listed + unnamedTwins

def inPassage (p : Person) : Bool :=
  if p = «leah» then decide ((words.drop 2).take 3 = ["מעיילי", "לה", "ללאה"]) else
  if p = «jacob» then decide ((words.drop 30).take 3 = ["שמסר", "לה", "יעקב"]) else
  if p = «rachel» then decide ((words.drop 32).take 2 = ["יעקב", "לרחל"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 49).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «dinah» then decide ((words.drop 65).take 3 = ["היתה", "עם", "דינה"]) else
  if p = «benjamin» then decide ((words.drop 78).take 3 = ["היתה", "עם", "בנימן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «leah» = true ∧
     inPassage «jacob» = true ∧
     inPassage «rachel» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «dinah» = true ∧
     inPassage «benjamin» = true ∧
     (words.drop 28).take 8 = ["מתוך", "סימנים", "שמסר", "לה", "יעקב", "לרחל", "ומסרתה", "ללאה"]) ∧
    (detected false k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «leah» = true ∧
     inPassage «jacob» = true ∧
     inPassage «rachel» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «dinah» = true ∧
     inPassage «benjamin» = true ∧
     (words.drop 52).take 10 = ["בכללן", "אתה", "מוצא", "שבעים", "בפרטן", "אתה", "מוצא", "שבעים", "חסר", "אחד"]) ∧
    (tally (70 - 1) 1 = 70) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignsPassedToLeah
