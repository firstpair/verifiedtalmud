import VerifiedTalmud.Catalog
/-! 40a:15–17. The flags mark Rosh HaShana and the New Moons. Both are needed, since from one alone one might think he agreed in the other. Rabbi Dosa is Rabbi Dosa ben Harkinas. The number counts blessings, the flag a separate blessing for Shabbat. Beit Shammai pray ten on Rosh HaShana falling on Shabbat; with an added one they would need eleven. -/
namespace Talmud.RabbiDosaAndTheElevenBlessings
open Catalog

def paragraph15 : List String := ["ואלא", "מאי", "להתנות", "למה", "לי", "לאיפלוגי", "בתרתי", "צריכא", "דאי", "אשמעינן", "ר\"ה", "הוה", "אמינא", "בהא", "קאמרי", "רבנן", "דלא", "משום", "דאתי", "לזלזולי", "ביה", "אבל", "בראשי", "חדשים", "של", "כל", "השנה", "כולה", "אימא", "מודו", "ליה", "לר'", "דוסא"]
def paragraph16 : List String := ["ואי", "אתמר", "בהא", "בהא", "קאמר", "ר'", "דוסא", "אבל", "בהך", "אימא", "מודה", "להו", "לרבנן", "צריכא"]
def paragraph17 : List String := ["מיתיבי", "ראש", "השנה", "שחל", "להיות", "בשבת", "בית", "שמאי", "אומרים", "מתפלל", "עשר", "ובית", "הלל", "אומרים", "מתפלל", "תשע", "ואם", "איתא", "בית", "שמאי", "אחת", "עשרה", "מבעי", "ליה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev casesStated (roshHashana newMoon : Bool) : Nat := (if roshHashana then 1 else 0) + (if newMoon then 1 else 0)
abbrev blessings (base : Nat) (separateShabbat : Bool) : Nat := if separateShabbat then base + 1 else base

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa-b-harkinas» then decide ((words.drop 32).take 1 = ["דוסא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     (words.drop 3).take 4 = ["למה", "לי", "לאיפלוגי", "בתרתי"]) ∧
    (casesStated true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     (words.drop 67).take 4 = ["אחת", "עשרה", "מבעי", "ליה"]) ∧
    (blessings 10 true = 11) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiDosaAndTheElevenBlessings
