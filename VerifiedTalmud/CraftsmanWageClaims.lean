import VerifiedTalmud.Catalog
/-! 46a:3–6. The flags record the craftsman’s proof and the owner’s oath, the two alternatives of the reading. The craftsman claims two and the owner admits one. -/
namespace Talmud.CraftsmanWageClaims
open Catalog

def paragraph3 : List String := ["איני", "והא", "תני", "רבה", "בר", "שמואל", "קצץ", "המע\"ה", "ואי", "לא", "מייתי", "ראיה", "פקע", "אמאי", "ישבע", "בעל", "הבית", "ויפסיד", "אומן", "אמר", "רב", "נחמן", "לצדדין", "קתני", "או", "מביא", "ראיה", "ויטול", "או", "ישבע", "בעל", "הבית", "ויפסיד", "אומן"]
def paragraph4 : List String := ["מיתיבי", "הנותן", "טליתו", "לאומן", "אומן", "אומר", "קצצת", "לי", "שתים", "והלה", "אומר", "לא", "קצצתי", "לך", "אלא", "אחת", "כל", "זמן", "שטלית", "ביד", "אומן", "על", "בעה\"ב", "להביא", "ראיה", "נתנה", "לו", "בזמנו", "נשבע", "ונוטל", "עבר", "זמנו", "המע\"ה"]
def paragraph5 : List String := ["בזמנו", "מיהא", "נשבע", "ונוטל", "אמאי", "ישבע", "בעה\"ב", "ויפסיד", "אומן"]
def paragraph6 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "הא", "מני", "ר'", "יהודה", "היא", "דאמר", "כל", "זמן", "ששבועה", "נוטה", "אצל", "בעה\"ב", "שכיר", "נשבע", "ונוטל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev collects (proof ownerSwears : Bool) := proof && !ownerSwears

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 2).take 4 = ["תני", "רבה", "בר", "שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 19).take 4 = ["אמר", "רב", "נחמן", "לצדדין"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 77).take 6 = ["רב", "נחמן", "בר", "יצחק", "הא", "מני"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 83).take 4 = ["ר'", "יהודה", "היא", "דאמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 10 = ["או", "מביא", "ראיה", "ויטול", "או", "ישבע", "בעל", "הבית", "ויפסיד", "אומן"]) ∧
    (collects p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c o : Nat) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 10 = ["קצצת", "לי", "שתים", "והלה", "אומר", "לא", "קצצתי", "לך", "אלא", "אחת"]) ∧
    (c = 2 → o = 1 → c - o = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CraftsmanWageClaims
