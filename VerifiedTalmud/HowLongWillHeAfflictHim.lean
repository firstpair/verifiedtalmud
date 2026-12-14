import VerifiedTalmud.Catalog
/-! 27b:19–20. Until the people murmured and told Ḥutzpit the interpreter to stop; the first flag marks the lecture, the second the protest. Once on Rosh HaShana the year before, once in Bekhorot in the incident of Rabbi Tzadok, who is not named here because his catalog entry is ambiguous, and once now. -/
namespace Talmud.HowLongWillHeAfflictHim
open Catalog

def paragraph19 : List String := ["היה", "רבן", "גמליאל", "יושב", "ודורש", "ור'", "יהושע", "עומד", "על", "רגליו", "עד", "שרננו", "כל", "העם", "ואמרו", "לחוצפית", "התורגמן", "עמוד", "ועמד"]
def paragraph20 : List String := ["אמרי", "עד", "כמה", "נצעריה", "וניזיל", "בר\"ה", "אשתקד", "צעריה", "בבכורות", "במעשה", "דר'", "צדוק", "צעריה", "הכא", "נמי", "צעריה", "תא", "ונעבריה"]

def words : List String := paragraph19 ++ paragraph20
abbrev afflictions (roshHashana bekhorot here : Nat) : Nat := roshHashana + bekhorot + here
abbrev keepsStanding (gamlielLecturing peopleProtested : Bool) := gamlielLecturing && !peopleProtested

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 1 = ["יהושע"]) else
  if p = «chutspit-the-translator» then decide ((words.drop 15).take 1 = ["לחוצפית"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «chutspit-the-translator» = true ∧
     (words.drop 10).take 9 = ["עד", "שרננו", "כל", "העם", "ואמרו", "לחוצפית", "התורגמן", "עמוד", "ועמד"]) ∧
    (keepsStanding true false = true ∧ keepsStanding true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «chutspit-the-translator» = true ∧
     (words.drop 19).take 5 = ["אמרי", "עד", "כמה", "נצעריה", "וניזיל"]) ∧
    (a = 1 → b = 1 → c = 1 → afflictions a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold afflictions
  omega

end Talmud.HowLongWillHeAfflictHim
