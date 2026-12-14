import VerifiedTalmud.Catalog
/-! 15b:7–8. Era 0 is Jacob’s time, era 1 the kingdom of Sheba, era 2 the Chaldeans. Rabbi Natan places Job in the days of Sheba and the Rabbis in the days of the Chaldeans, both after Moses; “some say” places him in Jacob’s time, married to Dinah. The first flag says Job lived after Moses, the second that the Divine Presence rested on him. Moses asked that the Divine Presence not rest on gentiles, and it was granted, so a prophet after Moses cannot be a gentile. -/
namespace Talmud.JobAfterMosesMustBeAnIsraelite
open Catalog

def paragraph7 : List String := ["רבי", "נתן", "אומר", "איוב", "בימי", "מלכות", "שבא", "היה", "שנאמר", "(איוב", "א,", "טו)", "ותפל", "שבא", "ותקחם", "וחכמים", "אומרים", "איוב", "בימי", "כשדים", "היה", "שנאמר", "(איוב", "א,", "יז)", "כשדים", "שמו", "שלשה", "ראשים", "ויש", "אומרים", "איוב", "בימי", "יעקב", "היה", "ודינה", "בת", "יעקב", "נשא", "כתיב", "הכא", "(איוב", "ב,", "י)", "כדבר", "אחת", "הנבלות", "תדברי", "וכתיב", "התם", "(בראשית", "לד,", "ז)", "כי", "נבלה", "עשה", "בישראל", "וכולהו", "תנאי", "סבירא", "להו", "דאיוב", "מישראל", "הוה", "לבר", "מיש", "אומרים"]
def paragraph8 : List String := ["דאי", "ס\"ד", "מאומות", "העולם", "הוה", "בתר", "דשכיב", "משה", "מי", "שריא", "שכינה", "על", "עובדי", "כוכבים", "והא", "אמר", "מר", "בקש", "משה", "שלא", "תשרה", "שכינה", "על", "עובדי", "כוכבים", "ונתן", "לו", "שנאמר", "(שמות", "לג,", "טז)", "ונפלינו", "אני", "ועמך"]

def words : List String := paragraph7 ++ paragraph8
abbrev afterMoses (era : Nat) : Bool := decide (era ≥ 1)
abbrev gentilePossible (livedAfterMoses prophesied : Bool) : Bool := !(livedAfterMoses && prophesied)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 0).take 4 = ["רבי", "נתן", "אומר", "איוב"]) else
  if p = «job-of-uz» then decide ((words.drop 0).take 4 = ["רבי", "נתן", "אומר", "איוב"]) else
  if p = «jacob» then decide ((words.drop 32).take 2 = ["בימי", "יעקב"]) else
  if p = «dinah» then decide ((words.drop 35).take 3 = ["ודינה", "בת", "יעקב"]) else
  if p = «moses» then decide ((words.drop 84).take 2 = ["בקש", "משה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «jacob» = true ∧
     inPassage «dinah» = true ∧
     inPassage «moses» = true ∧
     (words.drop 3).take 5 = ["איוב", "בימי", "מלכות", "שבא", "היה"]) ∧
    (afterMoses 1 = true ∧ afterMoses 2 = true ∧ afterMoses 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «jacob» = true ∧
     inPassage «dinah» = true ∧
     inPassage «moses» = true ∧
     (words.drop 84).take 10 = ["בקש", "משה", "שלא", "תשרה", "שכינה", "על", "עובדי", "כוכבים", "ונתן", "לו"]) ∧
    (gentilePossible (afterMoses 1) true = false ∧ gentilePossible (afterMoses 0) true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JobAfterMosesMustBeAnIsraelite
