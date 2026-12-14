import VerifiedTalmud.Catalog
/-! 19a:10–12. Where both “law” (torah) and “statute” (ḥukka) are written. The flags mark each word. “So shall he do” counts as “statute.” The first flag marks “law,” the second “so shall he do.” -/
namespace Talmud.TorahAndStatuteIndispensable
open Catalog

def paragraph10 : List String := ["אמר", "רב", "כל", "מקום", "שנאמר", "תורה", "וחוקה", "אינו", "אלא", "לעכב", "קא", "ס\"ד", "תרתי", "בעיא", "כדכתיב", "(במדבר", "יט,", "ב)", "זאת", "חוקת", "התורה"]
def paragraph11 : List String := ["(סימן", "נת\"ץ", "יקמ\"ל)"]
def paragraph12 : List String := ["והרי", "נזיר", "דלא", "כתיבא", "ביה", "אלא", "תורה", "ואמר", "רב", "תנופה", "בנזיר", "מעכבא", "שאני", "התם", "כיון", "דכתיב", "כן", "יעשה", "כמאן", "דכתיבא", "בהו", "חוקה", "דמי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev indispensable (torah statute : Bool) := torah && statute
abbrev nazirIndispensable (torah soShallHeDo : Bool) := torah && soShallHeDo

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 4 = ["אמר", "רב", "כל", "מקום"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 8 = ["כל", "מקום", "שנאמר", "תורה", "וחוקה", "אינו", "אלא", "לעכב"]) ∧
    (indispensable true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 36).take 6 = ["שאני", "התם", "כיון", "דכתיב", "כן", "יעשה"]) ∧
    (nazirIndispensable true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TorahAndStatuteIndispensable
