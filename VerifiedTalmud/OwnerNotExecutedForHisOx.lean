import VerifiedTalmud.Catalog
/-! 15b:5–6. This follows the verse as Ḥizkiya and his school read it. Let m be the court for a man and b the court for an animal. -/
namespace Talmud.OwnerNotExecutedForHisOx
open Catalog

def paragraph5 : List String := ["אדרבה", "משום", "היא", "גופה", "קטל", "איהו", "לא", "תיסגי", "ליה", "בממונא", "אלא", "בקטלא", "קטל", "שורו", "ליפרוק", "נפשיה", "בממונא", "אלא", "אמר", "חזקיה", "וכן", "תנא", "דבי", "חזקיה", "אמר", "קרא", "(במדבר", "לה,", "כא)", "מות", "יומת", "המכה", "רוצח", "הוא", "על", "רציחתו", "אתה", "הורגו", "ואי", "אתה", "הורגו", "על", "רציחת", "שורו"]
def paragraph6 : List String := ["איבעיא", "להו", "שור", "סיני", "בכמה", "מי", "גמר", "שעה", "מדורות", "או", "לא", "תא", "שמע", "דתני", "רמי", "בר", "יחזקאל", "(שמות", "יט,", "יג)", "אם", "בהמה", "אם", "איש", "לא", "יחיה", "מה", "איש", "בכ\"ג", "אף", "בהמה", "בכ\"ג:"]

def words : List String := paragraph5 ++ paragraph6
abbrev executed (ownAct oxAct : Bool) := ownAct

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 18).take 2 = ["אמר", "חזקיה"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 58).take 3 = ["רמי", "בר", "יחזקאל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 34).take 10 = ["על", "רציחתו", "אתה", "הורגו", "ואי", "אתה", "הורגו", "על", "רציחת", "שורו"]) ∧
    (executed false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (m b : Nat) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 64).take 6 = ["אם", "בהמה", "אם", "איש", "לא", "יחיה"]) ∧
    (m = 23 → b = m → b = 23) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OwnerNotExecutedForHisOx
