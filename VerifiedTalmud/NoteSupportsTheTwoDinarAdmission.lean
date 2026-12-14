import VerifiedTalmud.Catalog
/-! 4b:5–7. The first flag says the note supports his admission, the second that his admission amounts to “here you are.” Such an admission obligates an oath unless the note itself supports it, as it does for the two dinars that its plural wording implies. The note implies two dinars. Rabbi Akiva exempts a debtor who admits three, as one returning a lost item; the objection infers that one who admits only the two would be obligated, so “here you are” obligates. -/
namespace Talmud.NoteSupportsTheTwoDinarAdmission
open Catalog

def paragraph5 : List String := ["אלא", "לעולם", "שתים", "פטור", "והילך", "חייב", "ושאני", "הכא", "דקא", "מסייע", "ליה", "שטרא"]
def paragraph6 : List String := ["אי", "נמי", "משום", "דהוה", "ליה", "שטר", "שעבוד", "קרקעות", "ואין", "נשבעין", "על", "כפירת", "שעבוד", "קרקעות"]
def paragraph7 : List String := ["איכא", "דמותיב", "מסיפא", "ר\"ע", "אומר", "אינו", "אלא", "כמשיב", "אבידה", "ופטור", "טעמא", "דאמר", "שלש", "הא", "שתים", "חייב", "והא", "שטר", "(כיון)", "דקא", "מודי", "ביה", "כהילך", "דמי", "ש\"מ", "הילך", "חייב"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev oathOwed (noteSupports hereYouAre : Bool) := hereYouAre && !noteSupports
abbrev akivaExempt (noted admitted : Nat) : Bool := decide (admitted > noted)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 29).take 6 = ["ר\"ע", "אומר", "אינו", "אלא", "כמשיב", "אבידה"]) else
  false

theorem textualCase (s h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 6 = ["ושאני", "הכא", "דקא", "מסייע", "ליה", "שטרא"]) ∧
    (oathOwed s h = true ↔ h = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 36).take 6 = ["טעמא", "דאמר", "שלש", "הא", "שתים", "חייב"]) ∧
    (akivaExempt 2 3 = true ∧ akivaExempt 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoteSupportsTheTwoDinarAdmission
