import VerifiedTalmud.Catalog
/-! 15b:1–2. The flags record adornment and rejection; the verse addresses one who is rejected. Count the first synagogue and the twelve that followed. In the last the child’s stammer made the verse sound as if it named Elisha. -/
namespace Talmud.ThirteenSynagogues
open Catalog

def paragraph1 : List String := ["לינוקא", "פסוק", "לי", "פסוקך", "א\"ל", "(ירמיהו", "ד,", "ל)", "ואת", "שדוד", "מה", "תעשי", "כי", "תלבשי", "שני", "כי", "תעדי", "עדי", "זהב", "כי", "תקרעי", "בפוך", "עיניך", "לשוא", "תתיפי", "וגו'"]
def paragraph2 : List String := ["עייליה", "לבי", "כנישתא", "אחריתי", "עד", "דעייליה", "לתליסר", "בי", "כנישתא", "כולהו", "פסקו", "ליה", "כי", "האי", "גוונא", "לבתרא", "א\"ל", "פסוק", "לי", "פסוקך", "א\"ל", "(תהלים", "נ,", "טז)", "ולרשע", "אמר", "אלהים", "מה", "לך", "לספר", "חקי", "וגו'", "ההוא", "ינוקא", "הוה", "מגמגם", "בלישניה", "אשתמע", "כמה", "דאמר", "ליה", "ולאלישע", "אמר", "אלהים", "איכא", "דאמרי", "סכינא", "הוה", "בהדיה", "וקרעיה", "ושדריה", "לתליסר", "בי", "כנישתי", "ואיכא", "דאמרי", "אמר", "אי", "הואי", "בידי", "סכינא", "הוה", "קרענא", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev availed (adorned rejected : Bool) := adorned && !rejected

def inPassage (p : Person) : Bool :=
  if p = «elisha-ben-abuya» then decide ((words.drop 67).take 1 = ["ולאלישע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «elisha-ben-abuya» = true ∧
     (words.drop 23).take 2 = ["לשוא", "תתיפי"]) ∧
    (availed a true = false ∧ (availed a false = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (first later : Nat) :
    (inPassage «elisha-ben-abuya» = true ∧
     (words.drop 30).take 5 = ["עד", "דעייליה", "לתליסר", "בי", "כנישתא"]) ∧
    (first = 1 → later = 12 → first + later = 13) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirteenSynagogues
