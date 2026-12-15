import VerifiedTalmud.Catalog
/-! 56b:13–15. Titus claims this God has power only over water: Pharaoh and Sisera were both drowned. The heavenly voice calls him a wicked descendant of Esau. Four zuz a day for thirty days is one hundred twenty zuz; after that the gnat grew used to the noise. -/
namespace Talmud.GnatAndTheSmithsHammer
open Catalog

def paragraph13 : List String := ["עמד", "עליו", "נחשול", "שבים", "לטובעו", "אמר", "כמדומה", "אני", "שאלהיהם", "של", "אלו", "אין", "גבורתו", "אלא", "במים", "בא", "פרעה", "טבעו", "במים", "בא", "סיסרא", "טבעו", "במים", "אף", "הוא", "עומד", "עלי", "לטובעני", "במים", "אם", "גבור", "הוא", "יעלה", "ליבשה", "ויעשה", "עמי", "מלחמה", "יצתה", "בת", "קול", "ואמרה", "לו", "רשע", "בן", "רשע", "בן", "בנו", "של", "עשו", "הרשע", "בריה", "קלה", "יש", "לי", "בעולמי", "ויתוש", "שמה"]
def paragraph14 : List String := ["אמאי", "קרי", "לה", "בריה", "קלה", "דמעלנא", "אית", "לה", "ומפקנא", "לית", "לה"]
def paragraph15 : List String := ["עלה", "ליבשה", "ותעשה", "עמה", "מלחמה", "עלה", "ליבשה", "בא", "יתוש", "ונכנס", "בחוטמו", "ונקר", "במוחו", "שבע", "שנים", "יומא", "חד", "הוה", "קא", "חליף", "אבבא", "דבי", "נפחא", "שמע", "קל", "ארזפתא", "אישתיק", "אמר", "איכא", "תקנתא", "כל", "יומא", "מייתו", "נפחא", "ומחו", "קמיה", "לנכרי", "יהיב", "ליה", "ארבע", "זוזי", "לישראל", "אמר", "ליה", "מיסתייך", "דקא", "חזית", "בסנאך", "עד", "תלתין", "יומין", "עבד", "הכי", "מכאן", "ואילך", "כיון", "דדש", "דש"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev drownedInWater (p : Person) : Bool := decide (p = «pharaoh») || decide (p = «sisera»)
abbrev paid (days perDay : Nat) : Nat := days * perDay

def inPassage (p : Person) : Bool :=
  if p = «pharaoh» then decide ((words.drop 15).take 2 = ["בא", "פרעה"]) else
  if p = «sisera» then decide ((words.drop 19).take 2 = ["בא", "סיסרא"]) else
  if p = «esau» then decide ((words.drop 47).take 2 = ["של", "עשו"]) else
  false

theorem textualCase  :
    (inPassage «pharaoh» = true ∧
     inPassage «sisera» = true ∧
     inPassage «esau» = true ∧
     (words.drop 15).take 8 = ["בא", "פרעה", "טבעו", "במים", "בא", "סיסרא", "טבעו", "במים"]) ∧
    (drownedInWater «pharaoh» = true ∧ drownedInWater «sisera» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «pharaoh» = true ∧
     inPassage «sisera» = true ∧
     inPassage «esau» = true ∧
     (words.drop 104).take 5 = ["לנכרי", "יהיב", "ליה", "ארבע", "זוזי"]) ∧
    (paid 30 4 = 120) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GnatAndTheSmithsHammer
