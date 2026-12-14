import VerifiedTalmud.Catalog
/-! 5b:15–16. The first flag says the person is able to study Torah, the second that he studies. God weeps over one who can and does not, and over one who cannot and still does; the third is a leader who lords over the community. The flags record a fall from a high roof and a landing in a deep pit. Rabbi described the fall as both together. -/
namespace Talmud.ThreeOverWhomGodWeeps
open Catalog

def paragraph15 : List String := ["תנו", "רבנן", "שלשה", "הקב\"ה", "בוכה", "עליהן", "בכל", "יום", "על", "שאפשר", "לעסוק", "בתורה", "ואינו", "עוסק", "ועל", "שאי", "אפשר", "לעסוק", "בתורה", "ועוסק", "ועל", "פרנס", "המתגאה", "על", "הצבור"]
def paragraph16 : List String := ["רבי", "הוה", "נקיט", "ספר", "קינות", "וקא", "קרי", "בגויה", "כי", "מטא", "להאי", "פסוקא", "(איכה", "ב,", "א)", "השליך", "משמים", "ארץ", "נפל", "מן", "ידיה", "אמר", "מאיגרא", "רם", "לבירא", "עמיקתא"]

def words : List String := paragraph15 ++ paragraph16
abbrev godWeepsOverStudy (ableToStudy studies : Bool) := ableToStudy != studies
abbrev greatFall (fromHigh intoDeep : Bool) := fromHigh && intoDeep

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 25).take 5 = ["רבי", "הוה", "נקיט", "ספר", "קינות"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 12 = ["על", "שאפשר", "לעסוק", "בתורה", "ואינו", "עוסק", "ועל", "שאי", "אפשר", "לעסוק", "בתורה", "ועוסק"]) ∧
    (godWeepsOverStudy a s = true ↔ (a = true ∧ s = false) ∨ (a = false ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (h d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 47).take 4 = ["מאיגרא", "רם", "לבירא", "עמיקתא"]) ∧
    (greatFall h d = true ↔ h = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.ThreeOverWhomGodWeeps
