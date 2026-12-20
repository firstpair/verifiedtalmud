import VerifiedTalmud.Catalog
/-! 61b:4–5, 61b:6, 61b:7–8. For the analogies in Rabba’s citation, time is common to the offerings and impurity admits an exception. Choosing the feature to match switches which candidate survives. Compare reading the earlier phrase as requiring the entire group with Rav Ashi’s challenge that it might mean any uncircumcised person. Assume the group is nonempty. Only a mixed group distinguishes these premises. In the rival earlier readings both disqualify an entirely unfit group at slaughter. At sprinkling Rabba extends the leniency even to the whole group while Rav Ḥisda would disqualify even a part. Compare these readings before Rav Ashi’s challenge. -/
namespace Talmud.WhichRiteDoesThisRestrict
open Catalog

def paragraph4 : List String := ["נראה", "למי", "דומה", "דנין", "דבר", "שאינו", "נוהג", "בכל", "הזבחים", "מדבר", "שאינו", "נוהג", "בכל", "הזבחים", "ואל", "יוכיח", "זמן", "שנוהג", "בכל", "הזבחים"]
def paragraph5 : List String := ["או", "כלך", "לדרך", "זו", "דנין", "דבר", "שלא", "הותר", "מכללו", "מדבר", "שלא", "הותר", "מכללו", "ואל", "תוכיח", "טומאה", "שהותרה", "מכללה"]
def paragraph6 : List String := ["ת\"ל", "(שמות", "יב,", "כה)", "זאת", "מאי", "זאת", "אילימא", "דכולה", "ערלה", "פסלה", "מקצתה", "לא", "פסלה", "האי", "מוכל", "ערל", "נפקא"]
def paragraph7 : List String := ["אלא", "לאו", "הכי", "קתני", "ת\"ל", "וכל", "ערל", "כולה", "ערלה", "פסלה", "מקצתה", "לא", "פסלה", "וכי", "תימא", "הוא", "הדין", "לזריקה", "דכולה", "ערלה", "מיהא", "פסלה", "ת\"ל", "זאת", "בשחיטה", "הוא", "דכולה", "ערלה", "מיהא", "פסלה", "אבל", "זריקה", "אפילו", "כולה", "ערלה", "נמי", "לא", "פסלה"]
def paragraph8 : List String := ["וכי", "תימא", "מאי", "קולא", "דזריקה", "דאין", "מחשבת", "אוכלין", "בזריקה"]
def context61bp2 : List String := ["אמר", "רבה", "מנא", "אמינא", "לה", "דתניא", "יכול", "יפסול", "בני", "חבורה", "הבאין", "עמו", "ודין", "הוא", "הואיל", "וערלה", "פוסלת", "וטומאה", "פוסלת", "מה", "טומאה", "לא", "עשה", "בה", "מקצת", "טומאה", "ככל", "טומאה", "אף", "ערלה", "לא", "עשה", "בה", "מקצת", "ערלה", "ככל", "ערלה"]
def context61bp9 : List String := ["ורב", "חסדא", "אדרבה", "לאידך", "גיסא", "ת\"ל", "וכל", "ערל", "כולה", "ערלה", "פסלה", "מקצתה", "לא", "פסלה", "אבל", "זריקה", "אפילו", "מקצתה", "נמי", "פסלה", "וכי", "תימא", "הוא", "הדין", "לזריקה", "דעד", "דאיכא", "כולה", "ערלה", "לא", "פסלה", "ת\"ל", "זאת", "שחיטה", "הוא", "דמקצתה", "לא", "פסלה", "אבל", "זריקה", "אפילו", "מקצתה", "פסלה"]
def context61bp11 : List String := ["מתקיף", "לה", "רב", "אשי", "ממאי", "דהאי", "וכל", "ערל", "כולה", "משמע", "דילמא", "האי", "וכל", "ערל", "משמע", "כל", "דהו", "ערלה", "כתב", "רחמנא", "זאת", "דעד", "דאיכא", "כולה", "ערלה", "לא", "פסלה", "לא", "שנא", "בשחיטה", "ולא", "שנא", "בזריקה", "אלא", "אמר", "רב", "אשי", "רב", "חסדא", "ורבה"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

def comparator (common exceptional prioritizeScope : Bool) :=
  if prioritizeScope then !common else !exceptional
def rejects (slaughter allUnfit someUnfit strictSprinkle : Bool) :=
  if slaughter then allUnfit else strictSprinkle && someUnfit

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context61bp2.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rav-chisda» then decide ((context61bp9.drop 0).take 2 = ["ורב", "חסדא"]) else
  if p = «rav-ashi» then decide ((context61bp11.drop 0).take 4 = ["מתקיף", "לה", "רב", "אשי"]) else
  false

theorem competingAnalogies (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 14).take 6 = ["ואל", "יוכיח", "זמן", "שנוהג", "בכל", "הזבחים"] ∧
     (words.drop 33).take 5 = ["ואל", "תוכיח", "טומאה", "שהותרה", "מכללה"]) ∧
    (comparator false true s ≠ comparator true false s ∧ (comparator false true s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem whyThis (a s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context61bp11.drop 10).take 8 = ["דילמא", "האי", "וכל", "ערל", "משמע", "כל", "דהו", "ערלה"] ∧
     (words.drop 45).take 11 = ["אילימא", "דכולה", "ערלה", "פסלה", "מקצתה", "לא", "פסלה", "האי", "מוכל", "ערל", "נפקא"]) ∧
    ((a = true → s = true) → (a ≠ s ↔ a = false ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem oppositeExtensions (r a s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 80).take 6 = ["בשחיטה", "הוא", "דכולה", "ערלה", "מיהא", "פסלה"] ∧
     (words.drop 86).take 8 = ["אבל", "זריקה", "אפילו", "כולה", "ערלה", "נמי", "לא", "פסלה"] ∧
     (words.drop 99).take 4 = ["דאין", "מחשבת", "אוכלין", "בזריקה"]) ∧
    (rejects r a s true ≠ rejects r a s false ↔ r = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> cases s <;> decide

end Talmud.WhichRiteDoesThisRestrict
