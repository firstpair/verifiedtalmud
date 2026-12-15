import VerifiedTalmud.Catalog
/-! 20b:2–5. The first flag marks that both kinds of teruma are already impure, the second that one of them is only in suspense. Rabbi Yosei (the Tanna Rabbi Yosei ben Ḥalafta) concedes burning impure with impure, but not teruma in suspense, since Elijah may yet come and declare it pure. View 0 is Rabbi Shimon’s reading of Rabbi Yehoshua, which burns suspended teruma with impure teruma; view 1 is Rabbi Yosei’s reading, which allows burning together only when nothing is in suspense. Rav Ḥisda assigns each tradition to one of these Tannaim. -/
namespace Talmud.ElijahMightPurifyTheSuspended
open Catalog

def paragraph2 : List String := ["רב", "חסדא", "רמי", "פיסחא", "אפיסחא", "ומשני", "מי", "א\"ר", "יהושע", "שתיהן", "כאחת"]
def paragraph3 : List String := ["ורמינהו", "א\"ר", "יוסי", "אין", "הנדון", "דומה", "לראיה", "כשהעידו", "רבותינו", "על", "מה", "העידו", "אם", "על", "הבשר", "שנטמא", "בולד", "הטומאה", "ששורפין", "אותו", "עם", "הבשר", "שנטמא", "באב", "הטומאה", "זה", "טמא", "וזה", "טמא"]
def paragraph4 : List String := ["אם", "על", "השמן", "שנפסל", "בטבול", "יום", "שמדליקין", "אותו", "בנר", "שנטמא", "בטמא", "מת", "זה", "פסול", "וזה", "טמא", "אף", "אנו", "מודים", "בתרומה", "שנטמאת", "בולד", "הטומאה", "ששורפין", "אותה", "עם", "התרומה", "שנטמאת", "באב", "הטומאה", "אבל", "היאך", "נשרוף", "אפילו", "תלויה", "עם", "הטמאה", "שמא", "יבא", "אליהו", "ויטהרם"]
def paragraph5 : List String := ["ומשני", "הא", "ר\"ש", "ואליבא", "דר'", "יהושע", "הא", "ר'", "יוסי", "ואליבא", "דר'", "יהושע"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev burnTogether (bothImpure suspended : Bool) : Bool := bothImpure && !suspended
abbrev viewTogether (view : Nat) (suspended : Bool) : Bool := if view = 0 then true else !suspended

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 88).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 85).take 2 = ["דר'", "יהושע"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 77).take 4 = ["שמא", "יבא", "אליהו", "ויטהרם"]) ∧
    (burnTogether b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 89).take 2 = ["יוסי", "ואליבא"]) ∧
    (viewTogether 1 s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ElijahMightPurifyTheSuspended
