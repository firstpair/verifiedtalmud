import VerifiedTalmud.Catalog
/-! 103b:16, 103b:17. Take the three indicated letters in the order of Rabbi Yehuda ben Beteira’s allusion. To write the word in its ordinary form the first mem alone must change from final to medial. This motivates the proposed inference about Rav Ḥisda. Adopt just the distinction made in the objection, where the closed form ranks higher. Rank preservation in both directions forces the original form. -/
namespace Talmud.CanTheTwoMemFormsBeExchanged
open Catalog

def paragraph16 : List String := ["ומדפתוח", "ועשאו", "סתום", "כשר", "סתום", "נמי", "סתום", "ועשאו", "פתוח", "כשר"]
def paragraph17 : List String := ["מי", "דמי", "פתוח", "ועשאו", "סתום"]
def context103bp15 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "רבי", "יהודה", "בן", "בתירה", "אומר", "נאמר", "בשני", "ונסכיהם", "בששי", "ונסכיה", "בשביעי", "כמשפטם", "הרי", "מ\"ם", "יו\"ד", "מ\"ם", "מים", "מכאן", "רמז", "לניסוך", "מים", "מן", "התור'"]
def context103bp12 : List String := ["א\"ר", "יהודה", "מצינו", "שם", "קטן", "משם", "גדול:", "מי", "דמי", "מ\"ם", "דשם", "סתום", "מ\"ם", "דשמעון", "פתוח", "אמר", "רב", "חסדא", "זאת", "אומרת", "סתום", "ועשאו", "פתוח", "כשר"]
def context104ap1 : List String := ["עלויי", "קא", "מעלי", "ליה", "דאמר", "רב", "חסדא", "מ\"ם", "וסמ\"ך", "שבלוחות", "בנס", "היו", "עומדין", "אלא", "סתום", "ועשאו", "פתוח", "גרועי", "קא", "מגרע", "ליה", "דאמר", "ר'", "ירמיה", "ואיתימא", "ר'", "חייא", "בר", "אבא", "מנצפך", "צופים", "אמרום"]
def words : List String := paragraph16 ++ paragraph17

def noLowering (wasClosed nowClosed : Bool) := !wasClosed || nowClosed
def letters := ['ם','י','ם']
def medial (c : Char) := if c = 'ם' then 'מ' else c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((context103bp15.drop 6).take 5 = ["רבי", "יהודה", "בן", "בתירה", "אומר"]) else
  if p = «rav-chisda» then decide ((context103bp12.drop 15).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem homileticSpelling :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     inPassage «rav-chisda» = true ∧
     (context103bp15.drop 18).take 5 = ["הרי", "מ\"ם", "יו\"ד", "מ\"ם", "מים"] ∧
     (words.drop 0).take 4 = ["ומדפתוח", "ועשאו", "סתום", "כשר"] ∧
     (words.drop 6).take 4 = ["סתום", "ועשאו", "פתוח", "כשר"]) ∧
    (letters ≠ "מים".toList ∧ [medial 'ם', 'י', 'ם'] = "מים".toList) := by
  refine ⟨by decide, ?_⟩
  decide

theorem asymmetricRank (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (context104ap1.drop 0).take 4 = ["עלויי", "קא", "מעלי", "ליה"] ∧
     (context104ap1.drop 13).take 8 = ["אלא", "סתום", "ועשאו", "פתוח", "גרועי", "קא", "מגרע", "ליה"] ∧
     (words.drop 10).take 5 = ["מי", "דמי", "פתוח", "ועשאו", "סתום"]) ∧
    ((noLowering a b && noLowering b a) = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CanTheTwoMemFormsBeExchanged
