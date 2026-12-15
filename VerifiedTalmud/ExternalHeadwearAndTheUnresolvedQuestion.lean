import VerifiedTalmud.Catalog
/-! 15a:7–9. Rabbi Eliezer reads the verse as referring to hair. Under the external object reading, test whether phylacteries are the sole candidate. A cap or scarf supplies another candidate and defeats uniqueness. This leaves the substantive question undecided. -/
namespace Talmud.ExternalHeadwearAndTheUnresolvedQuestion
open Catalog

def paragraph7 : List String := ["מנודה", "מהו", "בתפילין", "תיקו", "מצורע", "מהו", "בתפילין", "ת\"ש", "(ויקרא", "יג,", "מה)", "והצרוע", "לרבות", "כ\"ג", "בגדיו", "יהיו", "פרומים", "שיהו", "מקורעים", "(ויקרא", "יג,", "מה)", "וראשו", "יהיה", "פרוע", "אין", "פריעה", "אלא", "גידול", "שער", "דברי", "ר\"א"]
def paragraph8 : List String := ["ר\"ע", "אומר", "נאמרה", "הוייה", "בראש", "ונאמרה", "הוייה", "בבגד", "מה", "הוייה", "האמורה", "בבגד", "דבר", "שחוץ", "מגופו", "אף", "הוייה", "בראש", "דבר", "שחוץ", "מגופו", "מאי", "לאו", "אתפילין"]
def paragraph9 : List String := ["אמר", "רב", "פפא", "לא", "אכומתא", "וסודרא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev singlesOut (externalRequired otherCandidate : Bool) := externalRequired && !otherCandidate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 31).take 1 = ["ר\"א"]) else
  if p = «rabbi-akiva» then decide ((words.drop 32).take 1 = ["ר\"ע"]) else
  if p = «rav-pappa» then decide ((words.drop 57).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 25).take 7 = ["אין", "פריעה", "אלא", "גידול", "שער", "דברי", "ר\"א"] ∧
     (words.drop 47).take 9 = ["אף", "הוייה", "בראש", "דבר", "שחוץ", "מגופו", "מאי", "לאו", "אתפילין"]) ∧
    (singlesOut true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 56).take 6 = ["אמר", "רב", "פפא", "לא", "אכומתא", "וסודרא"]) ∧
    (singlesOut e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExternalHeadwearAndTheUnresolvedQuestion
