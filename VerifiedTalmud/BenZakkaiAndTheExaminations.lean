import VerifiedTalmud.Catalog
/-! 41b:1–2. The flag says the time is when he taught. When he was a student, as when this incident happened, he was called ben Zakkai; when he taught, Rabban Yoḥanan ben Zakkai. The flag says the question is one of the examinations; the number counts witnesses who answer “I do not know”. In interrogations one such answer voids the testimony; in examinations it stands even when two say so. -/
namespace Talmud.BenZakkaiAndTheExaminations
open Catalog

def paragraph1 : List String := ["וקבעוה", "בשמיה", "כי", "הוה", "למד", "בן", "זכאי", "הוה", "קרי", "ליה", "כתלמיד", "היושב", "לפני", "רבו", "כי", "הוה", "לימד", "הוה", "קרי", "ליה", "רבן", "יוחנן", "בן", "זכאי", "כי", "קרי", "ליה", "בן", "זכאי", "על", "שם", "דמעיקרא", "וכי", "קרי", "ליה", "רבן", "יוחנן", "בן", "זכאי", "על", "שם", "דהשתא:"]
def paragraph2 : List String := ["מעשה", "ובדק", "כו'", "מה", "בין", "חקירות", "כו':", "מאי", "אפילו", "שנים", "אומרים", "פשיטא", "כי", "אמר", "אחד", "איני", "יודע", "עדותן", "קיימת", "כי", "אמרי", "בי", "תרי", "נמי", "עדותן", "קיימת"]

def words : List String := paragraph1 ++ paragraph2
abbrev styled (teaching : Bool) : String := if teaching then "רבן יוחנן בן זכאי" else "בן זכאי"
abbrev testimonyStands (examination : Bool) (unknowing : Nat) : Bool := examination || unknowing = 0

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 20).take 5 = ["רבן", "יוחנן", "בן", "זכאי", "כי"]) else
  false

theorem textualCase  :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 2).take 8 = ["כי", "הוה", "למד", "בן", "זכאי", "הוה", "קרי", "ליה"]) ∧
    (styled false = "בן זכאי" ∧ styled true = "רבן יוחנן בן זכאי") := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, rfl⟩

theorem consequence  :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 61).take 7 = ["כי", "אמרי", "בי", "תרי", "נמי", "עדותן", "קיימת"]) ∧
    (testimonyStands true 2 = true ∧ testimonyStands false 1 = false ∧ testimonyStands false 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenZakkaiAndTheExaminations
