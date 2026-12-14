import VerifiedTalmud.Catalog
/-! 13a:18–20. The flags record the phrase appearing in each verse. The comparison rests on its presence in both. The instruction on the synagogue roof in Nehardea has two parts. Missing either part departs from it. -/
namespace Talmud.SharedPhraseAndInstruction
open Catalog

def paragraph18 : List String := ["רבי", "יצחק", "ורבי", "אמי", "אמרי", "כאילו", "שופך", "דמים", "שנאמר", "(ישעיהו", "נז,", "ה)", "הנחמים", "באלים", "תחת", "כל", "עץ", "רענן", "שוחטי", "הילדים", "בנחלים", "תחת", "סעיפי", "הסלעים", "אל", "תקרי", "שוחטי", "אלא", "סוחטי"]
def paragraph19 : List String := ["רב", "אסי", "אמר", "כאילו", "עובד", "עבודת", "כוכבים", "כתיב", "הכא", "תחת", "כל", "עץ", "רענן", "וכתיב", "התם", "(דברים", "יב,", "ב)", "על", "ההרים", "הרמים", "ותחת", "כל", "עץ", "רענן"]
def paragraph20 : List String := ["רב", "יהודה", "ושמואל", "הוו", "קיימי", "אאיגרא", "דבי", "כנישתא", "דשף", "ויתיב", "בנהרדעא", "אמר", "ליה", "רב", "יהודה", "לשמואל", "צריך", "אני", "להשתין", "א\"ל", "שיננא", "אחוז", "באמתך", "והשתן", "לחוץ"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev sharedPhrase (here there : Bool) := here && there
abbrev instruction (hold outward : Bool) := hold && outward

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 1 = ["יצחק"]) else
  if p = «rabbi-ammi» then decide ((words.drop 3).take 1 = ["אמי"]) else
  if p = «rav-assi» then decide ((words.drop 29).take 2 = ["רב", "אסי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 54).take 3 = ["רב", "יהודה", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 69).take 1 = ["לשמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 36).take 6 = ["כתיב", "הכא", "תחת", "כל", "עץ", "רענן"]) ∧
    (sharedPhrase a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (h o : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 75).take 4 = ["אחוז", "באמתך", "והשתן", "לחוץ"]) ∧
    (instruction h o = false ↔ h = false ∨ o = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

end Talmud.SharedPhraseAndInstruction
