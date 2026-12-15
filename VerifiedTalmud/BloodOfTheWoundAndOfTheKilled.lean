import VerifiedTalmud.Catalog
/-! 35b:12–13. The first flag marks blood from an animal that was killed outright, the second blood of ritual slaughter; blood of a wound is neither. Rabbi Shimon says blood of a wound does not render food susceptible, and the Gemara infers that blood of the killed does, not that blood of slaughter does. Plain Rabbi Shimon in this baraita is taken to be Rabbi Shimon bar Yoḥai. The first flag marks blood from killing outright, the second ritual slaughter. Slaughter blood does not render food susceptible; the wound had to be stated because one might have equated killing part of the animal with killing all of it. -/
namespace Talmud.BloodOfTheWoundAndOfTheKilled
open Catalog

def paragraph12 : List String := ["ת\"ש", "ר\"ש", "אומר", "דם", "מגפתו", "אינו", "מכשיר", "מאי", "לאו", "הא", "דם", "שחיטה", "מכשיר", "לא", "הא", "דם", "חללים", "מכשיר", "אבל", "דם", "שחיטה", "מאי", "לא", "מכשיר"]
def paragraph13 : List String := ["לשמעינן", "דם", "שחיטה", "וכ\"ש", "דם", "מגפתו", "דם", "מגפתו", "איצטריכא", "ליה", "ס\"ד", "אמינא", "מה", "לי", "קטליה", "כולה", "מה", "לי", "קטליה", "פלגא"]

def words : List String := paragraph12 ++ paragraph13
abbrev rendersShimon (fullyKilled slaughter : Bool) : Bool := fullyKilled && !slaughter

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 4 = ["דם", "מגפתו", "אינו", "מכשיר"]) ∧
    (rendersShimon false s = false ∧ rendersShimon true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 36).take 8 = ["מה", "לי", "קטליה", "כולה", "מה", "לי", "קטליה", "פלגא"]) ∧
    (rendersShimon f true = false ∧ rendersShimon false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BloodOfTheWoundAndOfTheKilled
