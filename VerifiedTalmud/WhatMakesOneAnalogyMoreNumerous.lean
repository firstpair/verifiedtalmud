import VerifiedTalmud.Catalog
/-! 34b:17, 34b:18–19, 34b:20. Rav Huna proposes misuse for Rabbi Shimon. Both analogies have a verbal link. In a comparison that awards one point for each proposed link, neither wins when the links are equally weighted. Both mnemonics contain six words. Counting claim and denial as one exchange would produce the stated preference. This is an explicit example of grouping, since the text gives no numerical weights. Rav Pappa and Rav Huna son of Rav Yehoshua ask why Rabbi Shimon would object once the verbal analogy is available. The response places the objection earlier. Model availability as monotone from acquisition onward. -/
namespace Talmud.WhatMakesOneAnalogyMoreNumerous
open Catalog

def paragraph17 : List String := ["אדרבה", "מעדות", "הוה", "ליה", "למילף", "שכן", "תחטא", "מתחטא"]
def paragraph18 : List String := ["מסתברא", "ממעילה", "הוה", "ליה", "למילף", "שכן", "מעילה", "בכל", "נהנה", "בקבוע", "חומש", "ואשם"]
def paragraph19 : List String := ["אדרבה", "מעדות", "ה\"ל", "למילף", "שכן", "חטא", "הדיוט", "בשבועה", "תבעיה", "וכפריה", "ואואין", "הנך", "נפישין"]
def paragraph20 : List String := ["אלא", "מאי", "חוכא"]
def context34bp14 : List String := ["אמר", "להו", "רב", "הונא", "ומאי", "חוכא", "דלמא", "מזיד", "דלאו", "כשוגג", "בפקדון", "ממעילה", "ר\"ש", "גמר", "לה"]
def context34bp21 : List String := ["כי", "אתא", "רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "מבי", "רב", "אמרי", "היינו", "חוכא", "מכדי", "ר\"ש", "ג\"ש", "גמיר", "למה", "ליה", "דפריך", "מה", "לפקדון", "שכן", "לא", "עשה", "בו", "מושבע", "כנשבע", "מזיד", "כשוגג"]
def context34bp16 : List String := ["מסתברא", "ממעילה", "הוה", "ליה", "למילף", "שכן", "מעילה", "ממעילה"]
def context34bp22 : List String := ["ומאי", "חוכא", "דלמא", "כי", "פריך", "מקמי", "דתיקום", "ליה", "ג\"ש", "בתר", "דקמא", "ליה", "ג\"ש", "לא", "פריך"]
def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20

def misuse := ["מעילה","בכל","נהנה","בקבוע","חומש","ואשם"]
def testimony := ["חטא","הדיוט","בשבועה","תבעיה","וכפריה","ואואין"]
def groupedClaims := ["חטא","הדיוט","בשבועה","תביעה וכפירה","ואואין"]

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context34bp14.drop 0).take 4 = ["אמר", "להו", "רב", "הונא"]) else
  if p = «shimon-bar-yochai» then decide ((context34bp14.drop 12).take 3 = ["ר\"ש", "גמר", "לה"]) else
  if p = «rav-pappa» then decide ((context34bp21.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context34bp21.drop 4).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem rivalPairs (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context34bp16.drop 5).take 3 = ["שכן", "מעילה", "ממעילה"] ∧
     (words.drop 0).take 8 = ["אדרבה", "מעדות", "הוה", "ליה", "למילף", "שכן", "תחטא", "מתחטא"]) ∧
    (((if a then 1 else 0 : Nat) = (if b then 1 else 0 : Nat)) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem wordCountIsInsufficient :
    ((words.drop 13).take 7 = ["שכן", "מעילה", "בכל", "נהנה", "בקבוע", "חומש", "ואשם"] ∧
     (words.drop 24).take 9 = ["שכן", "חטא", "הדיוט", "בשבועה", "תבעיה", "וכפריה", "ואואין", "הנך", "נפישין"]) ∧
    (misuse.length = testimony.length ∧ misuse.length = groupedClaims.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem beforeAndAfter (o a d : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context34bp21.drop 14).take 4 = ["מכדי", "ר\"ש", "ג\"ש", "גמיר"] ∧
     (context34bp22.drop 5).take 4 = ["מקמי", "דתיקום", "ליה", "ג\"ש"] ∧
     (words.drop 33).take 3 = ["אלא", "מאי", "חוכא"]) ∧
    (o < a → a ≤ d → ¬(a ≤ o) ∧ o < d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WhatMakesOneAnalogyMoreNumerous
