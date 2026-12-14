import VerifiedTalmud.Catalog
/-! 19a:20–21. The first flag marks the admission, the second saying it aloud; together they open the mouth to the Satan. Reish Lakish, written דארשב״ל, also says it but is not named here. The first flag marks the people’s words “almost like Sodom,” the second the prophet’s answer “hear the word of the Lord, rulers of Sodom.” -/
namespace Talmud.NotOpeningOnesMouthToTheSatan
open Catalog

def paragraph20 : List String := ["אמר", "אביי", "לא", "מבעי", "ליה", "לאינש", "למימר", "הכי", "דארשב\"ל", "וכן", "תנא", "משמיה", "דרבי", "יוסי", "לעולם", "אל", "יפתח", "אדם", "פיו", "לשטן"]
def paragraph21 : List String := ["ואמר", "רב", "יוסף", "מאי", "קראה", "שנאמר", "(ישעיהו", "א,", "ט)", "כמעט", "כסדום", "היינו", "מאי", "אהדר", "להו", "נביא", "שמעו", "דבר", "ה'", "קציני", "סדום:"]

def words : List String := paragraph20 ++ paragraph21
abbrev opensMouth (deservesWorse saysAloud : Bool) := deservesWorse && saysAloud
abbrev prophetAnswers (likenedToSodom prophetCalls : Bool) := likenedToSodom && prophetCalls

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "לא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 3 = ["דרבי", "יוסי", "לעולם"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 4 = ["ואמר", "רב", "יוסף", "מאי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 6 = ["לעולם", "אל", "יפתח", "אדם", "פיו", "לשטן"]) ∧
    (opensMouth true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 29).take 3 = ["כמעט", "כסדום", "היינו"]) ∧
    (prophetAnswers true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NotOpeningOnesMouthToTheSatan
