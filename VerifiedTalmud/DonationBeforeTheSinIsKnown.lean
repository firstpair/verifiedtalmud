import VerifiedTalmud.Catalog
/-! 25a:17–18. A sin offering brought before the sin is known cannot be an obligation, so it must be a donation. It protects him from suffering, since the Torah has compassion on the people of Israel. -/
namespace Talmud.DonationBeforeTheSinIsKnown
open Catalog

def paragraph17 : List String := ["גמ׳", "מ\"ט", "דר'", "אליעזר", "אי", "ס\"ד", "חובה", "היא", "מתיידע", "ליה", "אמאי", "מייתי", "חטאת", "אלא", "ש\"מ", "נדבה", "היא"]
def paragraph18 : List String := ["ורבנן", "עולה", "ושלמים", "הוא", "דאתו", "בנדר", "ונדבה", "אבל", "חטאת", "ואשם", "חובה", "נינהו", "ואשם", "תלוי", "היינו", "טעמא", "דמייתי", "מקמי", "דמתיידע", "ליה", "להגן", "עליו", "דהתורה", "חסה", "על", "גופן", "של", "ישראל"]

def words : List String := paragraph17 ++ paragraph18
abbrev consistentWithObligation (broughtBeforeKnown obligatory : Bool) := !broughtBeforeKnown || !obligatory
abbrev protects (broughtBeforeKnown torahSpares : Bool) := broughtBeforeKnown && torahSpares

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["אליעזר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 5 = ["מתיידע", "ליה", "אמאי", "מייתי", "חטאת"]) ∧
    (consistentWithObligation true o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 8 = ["להגן", "עליו", "דהתורה", "חסה", "על", "גופן", "של", "ישראל"]) ∧
    (protects true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.DonationBeforeTheSinIsKnown
