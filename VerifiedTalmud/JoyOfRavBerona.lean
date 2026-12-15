import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9b:18–20. The first flag marks that he is a great man, the second that he rejoices in mitzvot. Rabbi Ila asks Ulla to greet his brother Rav Berona publicly for both reasons; once he joined redemption to prayer and laughter did not leave his mouth all day. The first flag marks the morning prayer, the second that “Lord, open my lips” is said before it. Rabbi Yohanan requires the verse at the start of prayer, which would separate redemption from prayer; Rabbi Elazar answers that it is said in the evening prayer, so the morning juxtaposition is not interrupted. Rabbi Ila (רבי אלעא) is the Amora rabbi-ilaa. -/
namespace Talmud.JoyOfRavBerona
open Catalog

def paragraph18 : List String := ["אמר", "ליה", "רבי", "אלעא", "לעולא", "כי", "עיילת", "להתם", "שאיל", "בשלמא", "דרב", "ברונא", "אחי", "במעמד", "כל", "החבורה", "דאדם", "גדול", "הוא", "ושמח", "במצות", "זימנא", "חדא", "סמך", "גאולה", "לתפלה", "ולא", "פסיק", "חוכא", "מפומיה", "כוליה", "יומא."]
def paragraph19 : List String := ["היכי", "מצי", "סמיך", "והא", "א\"ר", "יוחנן", "בתחלה", "הוא", "אומר", "ה'", "שפתי", "תפתח", "ולבסוף", "הוא", "אומר", "יהיו", "לרצון", "אמרי", "פי", "וגו'"]
def paragraph20 : List String := ["אמר", "ר'", "אלעזר", "תהא", "בתפלה", "של", "ערבית."]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev greetPublicly (great rejoicesInMitzvot : Bool) := great && rejoicesInMitzvot
abbrev interruption (morning saysOpenMyLips : Bool) := morning && saysOpenMyLips

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 2).take 2 = ["רבי", "אלעא"]) else
  if p = «ulla» then decide ((words.drop 4).take 1 = ["לעולא"]) else
  if p = «rav-berona» then decide ((words.drop 10).take 2 = ["דרב", "ברונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 53).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-berona» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 16).take 5 = ["דאדם", "גדול", "הוא", "ושמח", "במצות"]) ∧
    (greetPublicly true true = true ∧ greetPublicly true false = false ∧ greetPublicly false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-berona» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 52).take 7 = ["אמר", "ר'", "אלעזר", "תהא", "בתפלה", "של", "ערבית."]) ∧
    (interruption true false = false ∧ interruption true true = true ∧ interruption false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JoyOfRavBerona
