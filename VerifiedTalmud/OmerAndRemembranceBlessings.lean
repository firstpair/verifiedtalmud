import VerifiedTalmud.Catalog
/-! 16a:14–15. The first flag marks that the omer is brought, the second that it is brought at Passover, the season of grain; together they bring blessing on the grain in the fields. ר"ע is Rabbi Akiva and Rabbi Yehuda is Rabbi Yehuda bar Il’ai. Verses of Remembrances (first flag) make the remembrance rise, and the baraita adds that it rises with the shofar (second flag); both are needed. -/
namespace Talmud.OmerAndRemembranceBlessings
open Catalog

def paragraph14 : List String := ["תניא", "א\"ר", "יהודה", "משום", "ר\"ע", "מפני", "מה", "אמרה", "תורה", "הביאו", "עומר", "בפסח", "מפני", "שהפסח", "זמן", "תבואה", "הוא", "אמר", "הקב\"ה", "הביאו", "לפני", "עומר", "בפסח", "כדי", "שתתברך", "לכם", "תבואה", "שבשדות", "ומפני", "מה", "אמרה", "תורה", "הביאו", "שתי", "הלחם", "בעצרת", "מפני", "שעצרת", "זמן", "פירות", "האילן", "הוא", "אמר", "הקב\"ה", "הביאו", "לפני", "שתי", "הלחם", "בעצרת", "כדי", "שיתברכו", "לכם", "פירות", "האילן"]
def paragraph15 : List String := ["ומפני", "מה", "אמרה", "תורה", "נסכו", "מים", "בחג", "אמר", "הקדוש", "ברוך", "הוא", "נסכו", "לפני", "מים", "בחג", "כדי", "שיתברכו", "לכם", "גשמי", "שנה", "ואמרו", "לפני", "בראש", "השנה", "מלכיות", "זכרונות", "ושופרות", "מלכיות", "כדי", "שתמליכוני", "עליכם", "זכרונות", "כדי", "שיעלה", "זכרוניכם", "לפני", "לטובה", "ובמה", "בשופר"]

def words : List String := paragraph14 ++ paragraph15
abbrev grainBlessed (omerBrought onPassover : Bool) := omerBrought && onPassover
abbrev rememberedForGood (remembranceVerses shofar : Bool) := remembranceVerses && shofar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["יהודה", "משום"]) else
  if p = «rabbi-akiva» then decide ((words.drop 3).take 2 = ["משום", "ר\"ע"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 9 = ["הביאו", "לפני", "עומר", "בפסח", "כדי", "שתתברך", "לכם", "תבואה", "שבשדות"]) ∧
    (grainBlessed true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 85).take 8 = ["זכרונות", "כדי", "שיעלה", "זכרוניכם", "לפני", "לטובה", "ובמה", "בשופר"]) ∧
    (rememberedForGood true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OmerAndRemembranceBlessings
