import VerifiedTalmud.Catalog
/-! 108a:5–6. “He obliterated” refers to this world and “they were obliterated” to the World-to-Come: two erasures, so the generation has no share in the World-to-Come. Rabbi Yehuda ben Beteira, who disagrees, is left unnamed because the catalog has two entries for him that cannot yet be told apart. The flags mark that the dead are being revived and that the souls belong to the flood generation. Then their souls burn them as in Gehenna. Rabbi Menaḥem bar Yosef has no catalog entry and is left unnamed. -/
namespace Talmud.FloodGenerationErasedTwice
open Catalog

def paragraph5 : List String := ["גמ׳", "ת\"ר", "דור", "המבול", "אין", "להם", "חלק", "לעולם", "הבא", "שנאמר", "(בראשית", "ז,", "כג)", "וימח", "את", "כל", "היקום", "אשר", "על", "פני", "האדמה", "וימח", "את", "כל", "היקום", "בעולם", "הזה", "וימחו", "מן", "הארץ", "לעולם", "הבא", "דברי", "ר\"ע", "ר\"י", "בן", "בתירא", "אומר", "לא", "חיין", "ולא", "נדונין", "שנאמר", "(בראשית", "ו,", "ג)", "לא", "ידון", "רוחי", "באדם", "לעולם", "לא", "דין", "ולא", "רוח", "דבר", "אחר", "לא", "ידון", "רוחי", "שלא", "תהא", "נשמתן", "חוזרת", "לנדנה"]
def paragraph6 : List String := ["ר'", "מנחם", "בר", "יוסף", "אומר", "אפילו", "בשעה", "שהקב\"ה", "מחזיר", "נשמות", "לפגרים", "מתים", "נשמתן", "קשה", "להם", "בגיהנם", "שנאמר", "(ישעיהו", "לג,", "יא)", "תהרו", "חשש", "תלדו", "קש", "רוחכם", "אש", "תאכלכם"]

def words : List String := paragraph5 ++ paragraph6
abbrev erasures (thisWorld worldToCome : Nat) : Nat := thisWorld + worldToCome
abbrev soulsAfflict (revived floodGeneration : Bool) : Bool := revived && floodGeneration

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 33).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 11 = ["וימח", "את", "כל", "היקום", "בעולם", "הזה", "וימחו", "מן", "הארץ", "לעולם", "הבא"]) ∧
    (a = 1 → b = 1 → erasures a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold erasures
  omega

theorem consequence (r f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 70).take 11 = ["אפילו", "בשעה", "שהקב\"ה", "מחזיר", "נשמות", "לפגרים", "מתים", "נשמתן", "קשה", "להם", "בגיהנם"]) ∧
    (soulsAfflict r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

end Talmud.FloodGenerationErasedTwice
