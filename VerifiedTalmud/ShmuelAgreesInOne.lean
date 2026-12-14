import VerifiedTalmud.Catalog
/-! 70b:2–3. The flags mark that the stipulation shortens the time for eating and that a stipulation is made. Shortening the time brings sacrifices to disqualification. Rabbi Shimon of the baraita is Rabbi Shimon bar Yoḥai. n counts the points: he agrees on one and disagrees on one. -/
namespace Talmud.ShmuelAgreesInOne
open Catalog

def paragraph2 : List String := ["ולא", "הודו", "לו", "חכמים", "לר'", "שמעון", "מפני", "שמביא", "קדשים", "לבית", "הפסול"]
def paragraph3 : List String := ["שמואל", "סבר", "לה", "כרבי", "שמעון", "בחדא", "ופליג", "עליה", "בחדא"]

def words : List String := paragraph2 ++ paragraph3
abbrev rabbisAllow (restrictsTime stipulation : Bool) : Bool := stipulation && !restrictsTime
abbrev agreements : Nat := 1
abbrev disagreements : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 3 = ["לר'", "שמעון", "מפני"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 5 = ["שמואל", "סבר", "לה", "כרבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 5 = ["מפני", "שמביא", "קדשים", "לבית", "הפסול"]) ∧
    (rabbisAllow true s = false ∧ rabbisAllow false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 8 = ["סבר", "לה", "כרבי", "שמעון", "בחדא", "ופליג", "עליה", "בחדא"]) ∧
    (n = agreements + disagreements → n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold agreements disagreements
  omega

end Talmud.ShmuelAgreesInOne
