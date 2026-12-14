import VerifiedTalmud.Catalog
/-! 52b:7–8. Count exile, the Chaldeans, the Ishmaelites and the evil inclination. The first two prooftexts stand in the preceding paragraph. -/
namespace Talmud.FourRegrets
open Catalog

def paragraph7 : List String := ["אמר", "רב", "חנא", "בר", "אחא", "אמרי", "בי", "רב", "ארבעה", "מתחרט", "עליהן", "הקב\"ה", "שבראם", "ואלו", "הן", "גלות", "כשדים", "וישמעאלים", "ויצר", "הרע", "גלות", "דכתיב", "(ישעיהו", "נב,", "ה)", "ועתה", "מה", "לי", "פה", "נאם", "ה'", "כי", "לקח", "עמי", "חנם", "וגו'", "כשדים", "דכתיב", "(ישעיהו", "כג,", "יג)", "הן", "ארץ", "כשדים", "זה", "העם", "לא", "היה"]
def paragraph8 : List String := ["ישמעאלים", "דכתיב", "(איוב", "יב,", "ו)", "ישליו", "אהלים", "לשודדים", "ובטוחות", "למרגיזי", "אל", "לאשר", "הביא", "אלוה", "בידו", "יצר", "הרע", "דכתיב", "(מיכה", "ד,", "ו)", "ואשר", "הרעתי"]

def words : List String := paragraph7 ++ paragraph8


theorem textualCase (a b c d : Nat) :
    ((words.drop 15).take 5 = ["גלות", "כשדים", "וישמעאלים", "ויצר", "הרע"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t f : Nat) :
    ((words.drop 48).take 2 = ["ישמעאלים", "דכתיב"] ∧
     (words.drop 63).take 3 = ["יצר", "הרע", "דכתיב"]) ∧
    (t = 4 → f = 2 → t - f = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourRegrets
