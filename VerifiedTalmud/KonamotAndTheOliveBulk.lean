import VerifiedTalmud.Catalog
/-! 22a:9–10. The first flag marks a konam rather than an oath, the second that the vow mentions eating. Rav Pappa says all agree one is liable for any amount of a konam, since it does not mention eating; when eating is mentioned, the olive-bulk applies. The flags are as before. The baraita, where Rabbi Meir says konamot are like oaths, speaks of measures, which presupposes an olive-bulk; the Gemara answers that he mentioned eating. Oaths always need an olive-bulk. -/
namespace Talmud.KonamotAndTheOliveBulk
open Catalog

def paragraph9 : List String := ["אמר", "רב", "פפא", "מחלוקת", "בשבועות", "אבל", "בקונמות", "דברי", "הכל", "בכל", "שהוא", "מאי", "טעמא", "קונמות", "נמי", "כיון", "דלא", "קא", "מדכר", "שמא", "דאכילה", "כדמפרש", "דמי"]
def paragraph10 : List String := ["מיתיבי", "שני", "קונמות", "מצטרפין", "שתי", "שבועות", "אין", "מצטרפות", "ר'", "מאיר", "אומר", "קונמות", "כשבועות", "ואי", "סלקא", "דעתך", "חייב", "בכל", "שהוא", "למה", "לי", "לצרף"]

def words : List String := paragraph9 ++ paragraph10
abbrev needsOliveBulk (konam mentionsEating : Bool) : Bool := !konam || mentionsEating

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-meir» then decide ((words.drop 32).take 3 = ["מאיר", "אומר", "קונמות"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 6 = ["אבל", "בקונמות", "דברי", "הכל", "בכל", "שהוא"]) ∧
    (needsOliveBulk true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 7 = ["שני", "קונמות", "מצטרפין", "שתי", "שבועות", "אין", "מצטרפות"]) ∧
    (needsOliveBulk false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.KonamotAndTheOliveBulk
