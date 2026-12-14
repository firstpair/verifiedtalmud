import VerifiedTalmud.Catalog
/-! 78b:1. Each flag records whether the cork sandal is permitted on that day. The answer is that there is no difference. The witness, Rabbi Yitzḥak bar Naḥmani, and Rabbi Elazar of Nineveh have no catalog entry. Count Rav Yehuda, Abaye, Rava and Rabba bar Rav Huna once each. -/
namespace Talmud.CorkSandalOnTheFast
open Catalog

def words : List String := ["שעם", "ביום", "הכפורים", "עמד", "רבי", "יצחק", "בר", "נחמני", "על", "רגליו", "ואמר", "אני", "ראיתי", "את", "רבי", "יהושע", "בן", "לוי", "שיצא", "בסנדל", "של", "שעם", "ביוה\"כ", "ואמינא", "ליה", "בתענית", "צבור", "מאי", "א\"ל", "לא", "שנא", "אמר", "רבה", "בר", "בר", "חנה", "אני", "ראיתי", "את", "רבי", "אלעזר", "דמן", "ננוה", "שיצא", "בסנדל", "של", "שעם", "בתענית", "צבור", "ואמינא", "ליה", "ביום", "הכפורים", "מאי", "א\"ל", "לא", "שנא", "רב", "יהודה", "נפיק", "בדהיטני", "אביי", "נפיק", "בדהוצי", "רבא", "נפיק", "(בדיבלי)", "רבה", "בר", "רב", "הונא", "כריך", "סודרא", "אכרעיה", "ונפיק"]

abbrev sameLaw (onYomKippur onPublicFast : Bool) := onYomKippur == onPublicFast

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 15).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 32).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 57).take 3 = ["רב", "יהודה", "נפיק"]) else
  if p = «abaye» then decide ((words.drop 61).take 2 = ["אביי", "נפיק"]) else
  if p = «rava» then decide ((words.drop 64).take 2 = ["רבא", "נפיק"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 67).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (y f : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 23).take 5 = ["ואמינא", "ליה", "בתענית", "צבור", "מאי"]) ∧
    (sameLaw y f = true ↔ y = f) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases f <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 57).take 4 = ["רב", "יהודה", "נפיק", "בדהיטני"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CorkSandalOnTheFast
