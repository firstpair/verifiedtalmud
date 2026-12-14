import VerifiedTalmud.Catalog
/-! 112b:16. Count two nights in a week of seven, as the story of Rabbi Ḥanina ben Dosa names them. The first decree allows no nights at all. Compare the numbers of permitted nights per week. -/
namespace Talmud.TwoNightsConcession
open Catalog

def words : List String := ["מעיקרא", "הוו", "שכיחי", "כולי", "יומא", "זמנא", "חדא", "פגעה", "ברבי", "חנינא", "בן", "דוסא", "אמרה", "ליה", "אי", "לאו", "דמכרזן", "עלך", "ברקיע", "הזהרו", "בחנינא", "ובתורתו", "סכנתיך", "אמר", "לה", "אי", "חשיבנא", "ברקיע", "גוזר", "אני", "עליך", "שלא", "תעבורי", "ביישוב", "לעולם", "אמרה", "ליה", "במטותא", "מינך", "שבק", "לי", "רווחא", "פורתא", "שבק", "לה", "לילי", "שבתות", "ולילי", "רביעיות"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 9).take 3 = ["חנינא", "בן", "דוסא"]) else
  false

theorem textualCase (a w : Nat) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 43).take 6 = ["שבק", "לה", "לילי", "שבתות", "ולילי", "רביעיות"]) ∧
    (a = 2 → w = 7 → w - a = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d c : Nat) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 28).take 7 = ["גוזר", "אני", "עליך", "שלא", "תעבורי", "ביישוב", "לעולם"]) ∧
    (d = 0 → c = 2 → d < c ∧ c - d = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoNightsConcession
