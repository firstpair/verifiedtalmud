import VerifiedTalmud.Catalog
/-! 35b:10–11. Such blood does not render food susceptible to impurity. The first flag is that a person killed it; the second that it died naturally. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. One might have said it makes no difference whether a man or the Angel of Death killed it, so he teaches that only blood of an animal killed by a person enables. -/
namespace Talmud.BloodOfTheNaturallyDead
open Catalog

def paragraph10 : List String := ["ת\"ש", "ר\"ש", "אומר", "דם", "המת", "אינו", "מכשיר", "מאי", "לאו", "הא", "דם", "שחיטה", "מכשיר", "לא", "הא", "דם", "חללים", "מכשיר", "אבל", "דם", "שחיטה", "מאי", "לא", "מכשיר"]
def paragraph11 : List String := ["לישמעינן", "דם", "שחיטה", "וכ\"ש", "דם", "המת", "דם", "המת", "איצטריכא", "ליה", "ס\"ד", "אמינא", "מה", "לי", "קטליה", "איהו", "מה", "לי", "קטליה", "מלאך", "המות", "קמ\"ל"]

def words : List String := paragraph10 ++ paragraph11
abbrev enables (killedByPerson naturalDeath : Bool) := killedByPerson && !naturalDeath

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 4 = ["ר\"ש", "אומר", "דם", "המת"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 4 = ["דם", "המת", "אינו", "מכשיר"]) ∧
    (enables k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 36).take 9 = ["מה", "לי", "קטליה", "איהו", "מה", "לי", "קטליה", "מלאך", "המות"]) ∧
    (enables true false = true ∧ enables false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BloodOfTheNaturallyDead
