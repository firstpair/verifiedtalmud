import VerifiedTalmud.Catalog
/-! 3a:16–17. The flags mark relations with a male, the act committed both ways, and Rabbi Yishmael’s view. With an animal one offering is due whatever one holds. Even for Rabbi Yishmael one who had relations with an animal and caused it to act on him brings one offering, because the second verse speaks of men. With a male, both ways, he brings two. -/
namespace Talmud.AnimalBothWaysOneOffering
open Catalog

def paragraph16 : List String := ["אלא", "רישא", "ר'", "ישמעאל", "ובמגדף", "סבר", "לה", "כר\"ע", "אי", "הכי", "ניתני", "נמי", "הבא", "על", "הבהמה", "והביא", "בהמה", "עליו"]
def paragraph17 : List String := ["הא", "אמר", "אביי", "הבא", "על", "הבהמה", "והביא", "בהמה", "עליו", "אף", "לר'", "ישמעאל", "אינו", "חייב", "אלא", "אחת", "דכי", "כתיב", "קרא", "בגברי", "כתיב"]

def words : List String := paragraph16 ++ paragraph17
abbrev offerings (withMale bothWays followsYishmael : Bool) : Nat := if withMale && bothWays && followsYishmael then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 18).take 3 = ["הא", "אמר", "אביי"]) else
  false

theorem textualCase (b y : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 10 = ["אי", "הכי", "ניתני", "נמי", "הבא", "על", "הבהמה", "והביא", "בהמה", "עליו"]) ∧
    (offerings false b y = 1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases y <;> decide

theorem consequence (m b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 5 = ["דכי", "כתיב", "קרא", "בגברי", "כתיב"]) ∧
    (offerings true true true = 2 ∧ offerings m b false = 1) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.AnimalBothWaysOneOffering
