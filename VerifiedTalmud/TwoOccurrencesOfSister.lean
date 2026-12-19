import VerifiedTalmud.Catalog
/-! 14a:10–12. Rabbi Akiva’s question concerns several relations in one person. With the analogy to separate people challenged, Rabbi Yitzḥak uses the later occurrence for cumulative liability. The Rabbis reserve it for the full sibling. Assume one independent use per phrase. For Rabbi Yitzḥak the text proposes learning the penalty from the warning or, in the continuation at 14b:1, using the earlier occurrence. Either route fills the remaining need. -/
namespace Talmud.TwoOccurrencesOfSister
open Catalog

def paragraph10 : List String := ["ולאידך", "נמי", "האי", "ודאי", "ק\"ו", "פריכא", "הוא", "אלא", "נפקא", "ליה", "(ויקרא", "כ,", "יז)", "מאחותו", "דסיפא"]
def paragraph11 : List String := ["ואידך", "אחותו", "דסיפא", "למה", "לי", "לחייבו", "על", "אחותו", "בת", "אביו", "ובת", "אמו", "לומר", "שאין", "עונשין", "מן", "הדין"]
def paragraph12 : List String := ["ואידך", "איבעית", "אימא", "גמר", "עונש", "מאזהרה", "ואיבעית", "אימא", "נפקא", "ליה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
def context14ap7 : List String := ["ור'", "יצחק", "הא", "מנא", "ליה", "נפקא", "ליה", "מק\"ו", "דתניא", "אמר", "ר\"ע", "שאלתי", "את", "רבן", "גמליאל", "ורבי", "יהושע", "באיטליז", "של", "עימאום", "שהלכו", "ליקח", "בהמה", "למשתה", "בנו", "של", "ר\"ג", "הבא", "על", "אחותו", "שהיא", "אחות", "אביו", "שהיא", "אחות", "אמו", "מהו", "[אינו]", "חייב", "על", "כולן", "אלא", "אחת", "או", "חייב", "על", "כל", "אחת", "ואחת"]
def context14ap9 : List String := ["ואידך", "ק\"ו", "פריכא", "הוא", "מה", "לנדה", "שכן", "גופין", "מוחלקין"]
def context14bp1 : List String := ["מאחותו", "דרישא"]
def available (laterUsed deriveFromWarning firstUsed : Bool) :=
  !laterUsed || deriveFromWarning || firstUsed
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((context14ap7.drop 0).take 2 = ["ור'", "יצחק"]) else
  if p = «rabbi-akiva» then decide ((context14ap7.drop 9).take 2 = ["אמר", "ר\"ע"]) else
  false

theorem textualCase (used : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 3 = ["ק\"ו", "פריכא", "הוא"] ∧
     (words.drop 13).take 2 = ["מאחותו", "דסיפא"] ∧
     (words.drop 20).take 7 = ["לחייבו", "על", "אחותו", "בת", "אביו", "ובת", "אמו"] ∧
     (words.drop 28).take 4 = ["שאין", "עונשין", "מן", "הדין"]) ∧
    (((context14ap9.drop 4).take 5 = ["מה", "לנדה", "שכן", "גופין", "מוחלקין"] ∧ (context14bp1.drop 0).take 2 = ["מאחותו", "דרישא"]) ∧ (available used false false = true ↔ used = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases used <;> decide

theorem consequence (warning early : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 35).take 7 = ["גמר", "עונש", "מאזהרה", "ואיבעית", "אימא", "נפקא", "ליה"]) ∧
    (((context14ap9.drop 4).take 5 = ["מה", "לנדה", "שכן", "גופין", "מוחלקין"] ∧ (context14bp1.drop 0).take 2 = ["מאחותו", "דרישא"]) ∧ (available true warning early = false ↔ warning = false ∧ early = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases warning <;> cases early <;> decide

end Talmud.TwoOccurrencesOfSister
