import VerifiedTalmud.Catalog
/-! 154a:4. The first flag assumes only one Rav Mari bar Raḥel; the second takes the version that Rava was his father rather than his brother. Rav’s approval of Rav Mari bar Raḥel then does not fit. It proposes two men of that name. The Rava here is the brother or father of Rav Mari bar Raḥel and is not taken as the famous Rava; Rav Mari bar Raḥel is not modeled because the passage itself splits him in two. -/
namespace Talmud.TwoMenNamedMariBarRachel
open Catalog

def words : List String := ["רבא", "אחוה", "דרב", "מרי", "בר", "רחל", "ואמרי", "לה", "אבוה", "דרב", "מרי", "בר", "רחל", "ללישנא", "בתרא", "קשיא", "הא", "דרב", "אכשריה", "לרב", "מרי", "בר", "רחל", "ומנייה", "בפורסיה", "דבבל", "דילמא", "תרי", "מרי", "בר", "רחל", "הוו"]

abbrev difficulty (oneMari fatherVersion : Bool) := oneMari && fatherVersion

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 17).take 2 = ["דרב", "אכשריה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 13).take 3 = ["ללישנא", "בתרא", "קשיא"]) ∧
    (difficulty true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (o f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 26).take 6 = ["דילמא", "תרי", "מרי", "בר", "רחל", "הוו"]) ∧
    (difficulty false f = false ∧ (difficulty o f = true → o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

end Talmud.TwoMenNamedMariBarRachel
