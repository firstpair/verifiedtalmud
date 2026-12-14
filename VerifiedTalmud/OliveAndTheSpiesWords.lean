import VerifiedTalmud.Catalog
/-! 53b:8–9. A heavenly voice compares Israel to an olive tree, whose best comes at its end. The verse says the people is stronger than we; he reads it as stronger than He. The name is linked to the catalog entry for Ḥinnana bar Pappa. -/
namespace Talmud.OliveAndTheSpiesWords
open Catalog

def paragraph8 : List String := ["מיד", "הניח", "ידיו", "על", "ראשו", "והיה", "צועק", "ובוכה", "ואמר", "לו", "שמא", "חס", "ושלום", "אין", "להם", "תקנה", "יצתה", "בת", "קול", "ואמרה", "לו", "(ירמיהו", "יא,", "טז)", "זית", "רענן", "יפה", "פרי", "תואר", "קרא", "ה'", "שמך", "מה", "זית", "זו", "אחריתו", "בסופו", "אף", "ישראל", "אחריתן", "בסופן"]
def paragraph9 : List String := ["(ירמיהו", "יא,", "טז)", "לקול", "המולה", "גדולה", "הצית", "אש", "עליה", "ורעו", "דליותיו", "אמר", "רבי", "חיננא", "בר", "פפא", "לקול", "מיליהן", "של", "מרגלים", "ניתרועעו", "דליותיהן", "של", "ישראל", "דאמר", "רבי", "חיננא", "בר", "פפא", "דבר", "גדול", "דברו", "מרגלים", "באותה", "שעה", "(במדבר", "יג,", "לא)", "כי", "חזק", "הוא", "ממנו", "אל", "תיקרי", "ממנו", "אלא", "ממנו", "כביכול", "שאפילו", "בעל", "הבית", "אינו", "יכול", "להוציא", "כליו", "משם"]

def words : List String := paragraph8 ++ paragraph9
abbrev remedyShown (voiceAnswered endIsGood : Bool) := voiceAnswered && endIsGood
abbrev spiesBoast (thanUs thanHim : Bool) := !thanUs && thanHim

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hananiah-b-pappus» then decide ((words.drop 54).take 3 = ["חיננא", "בר", "פפא"]) else
  false

theorem textualCase (v e : Bool) :
    (inPassage «rebbi-hananiah-b-pappus» = true ∧
     (words.drop 32).take 9 = ["מה", "זית", "זו", "אחריתו", "בסופו", "אף", "ישראל", "אחריתן", "בסופן"]) ∧
    (remedyShown v e = true ↔ v = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases e <;> decide

theorem consequence (u h : Bool) :
    (inPassage «rebbi-hananiah-b-pappus» = true ∧
     (words.drop 83).take 5 = ["אל", "תיקרי", "ממנו", "אלא", "ממנו"]) ∧
    (spiesBoast u h = true ↔ u = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases h <;> decide

end Talmud.OliveAndTheSpiesWords
