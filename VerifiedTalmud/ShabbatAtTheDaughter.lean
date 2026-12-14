import VerifiedTalmud.Catalog
/-! 86a:8–9. The flags record that he left his house for Shabbat and that he went to his daughter in the same town. A false second flag means he went to his son. The halakha follows Rabbi Shimon only for the daughter’s house. -/
namespace Talmud.ShabbatAtTheDaughter
open Catalog

def paragraph8 : List String := ["רבי", "שמעון", "אומר", "אפילו", "הניח", "ביתו", "והלך", "לשבות", "אצל", "בתו", "באותה", "העיר", "אינו", "אוסר", "שכבר", "הסיע", "מלבו:"]
def paragraph9 : List String := ["גמ׳", "אמר", "רב", "הלכה", "כר\"ש", "ודוקא", "בתו", "אבל", "בנו", "לא", "דאמרי", "אינשי", "נבח", "בך", "כלבא", "עול", "נבח", "בך", "גורייתא", "פוק:"]

def words : List String := paragraph8 ++ paragraph9
abbrev restricts (wentAway toDaughter : Bool) := !(wentAway && toDaughter)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["רבי", "שמעון", "אומר"]) else
  if p = «rav» then decide ((words.drop 18).take 3 = ["אמר", "רב", "הלכה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 8 = ["והלך", "לשבות", "אצל", "בתו", "באותה", "העיר", "אינו", "אוסר"]) ∧
    (restricts w true = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 5 = ["ודוקא", "בתו", "אבל", "בנו", "לא"]) ∧
    (restricts true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShabbatAtTheDaughter
