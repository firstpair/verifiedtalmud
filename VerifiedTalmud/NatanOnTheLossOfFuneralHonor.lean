import VerifiedTalmud.Catalog
/-! 47a:6–7. Compare two explanations offered for this overnight delay. If there is no disgrace to the deceased, the permission is compatible with either beneficiary. Rabbi Natan treats the deprivation as posthumous punishment. The Gemara infers whom the eulogy honors. Isolate the eulogy example without prescribing neglect of any funeral duty. -/
namespace Talmud.NatanOnTheLossOfFuneralHonor
open Catalog

def paragraph6 : List String := ["ת\"ש", "הלינו", "לכבודו", "לשמע", "עליו", "עיירות", "להביא", "לו", "מקוננות", "להביא", "לו", "ארון", "ותכריכין", "אינו", "עובר", "עליו", "שכל", "העושה", "אינו", "אלא", "לכבודו", "של", "מת", "ה\"ק", "כל", "העושה", "לכבודו", "של", "חי", "אין", "בו", "בזיון", "למת"]
def paragraph7 : List String := ["ת\"ש", "ר'", "נתן", "אומר", "סימן", "יפה", "למת", "שנפרעין", "ממנו", "לאחר", "מיתה", "מת", "שלא", "נספד", "ולא", "נקבר", "או", "שחיה", "גוררתו", "או", "שהיו", "גשמים", "מזלפין", "על", "מטתו", "זהו", "סימן", "יפה", "למת", "ש\"מ", "יקרא", "דשכבי", "הוא", "שמע", "מינה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev delay1461 (forDead noDisgrace : Bool) := forDead || noDisgrace
abbrev loss1461 (honorsDead eulogy : Bool) := honorsDead && !eulogy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 34).take 2 = ["ר'", "נתן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 1).take 2 = ["הלינו", "לכבודו"] ∧
     (words.drop 24).take 9 = ["כל", "העושה", "לכבודו", "של", "חי", "אין", "בו", "בזיון", "למת"]) ∧
    (delay1461 b true = true ∧ delay1461 (!b) true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h e : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 44).take 5 = ["מת", "שלא", "נספד", "ולא", "נקבר"] ∧
     (words.drop 62).take 6 = ["ש\"מ", "יקרא", "דשכבי", "הוא", "שמע", "מינה:"]) ∧
    (loss1461 h e = true ↔ h = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

end Talmud.NatanOnTheLossOfFuneralHonor
