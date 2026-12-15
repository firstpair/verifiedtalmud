import VerifiedTalmud.Catalog
/-! 55a:5–7. Ravina asks Rava (Ravina is entered as ravina-(i) by the project convention); the model names the asker. The flags mark that the act is with an animal and that the spare word he’era (Leviticus 20:19) is available for exposition. Rava applies the spare word to the initial stage with an animal, so one is liable. -/
namespace Talmud.RavinaAsksAboutTheInitialStage
open Catalog

def paragraph5 : List String := ["א\"ל", "רבינא", "לרבא", "המערה", "בזכור", "מהו"]
def paragraph6 : List String := ["המערה", "בזכור", "(ויקרא", "יח,", "כב)", "משכבי", "אשה", "כתיב", "ביה", "אלא", "המערה", "בבהמה", "מהו"]
def paragraph7 : List String := ["א\"ל", "אם", "אינו", "ענין", "להעראה", "דכתיבא", "גבי", "אחות", "אביו", "ואחות", "אמו", "דלא", "צריכא", "דהא", "איתקש", "להעראה", "דנדה", "תניהו", "ענין", "להעראה", "דבהמה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liableForInitial (withAnimal versePresent : Bool) : Bool := withAnimal && versePresent
abbrev asker : Person := «ravina-(i)»

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rava» then decide ((words.drop 2).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 3 = ["המערה", "בזכור", "מהו"]) ∧
    (asker = «ravina-(i)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a v : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 4 = ["תניהו", "ענין", "להעראה", "דבהמה"]) ∧
    (liableForInitial a v = true ↔ a = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

end Talmud.RavinaAsksAboutTheInitialStage
