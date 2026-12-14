import VerifiedTalmud.Catalog
/-! 8a:1. The flags mark a Torah scholar and a levy for the city wall. Reish Lakish follows Rava’s exposition: Israel is the wall, so scholars need no wall. The flags mark synagogues and study halls; either is one of the towers of the verse. -/
namespace Talmud.WallsAndTowersOfTorah
open Catalog

def words : List String := ["אלו", "ת\"ח", "ור\"ל", "סבר", "לה", "כדדרש", "רבא", "(שיר", "השירים", "ח,", "י)", "אני", "חומה", "זו", "כנסת", "ישראל", "ושדי", "כמגדלות", "אלו", "בתי", "כנסיות", "ובתי", "מדרשות"]

abbrev exempt (scholar forWall : Bool) := scholar && forWall
abbrev tower (synagogue studyHall : Bool) := synagogue || studyHall

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 2 = ["ור\"ל", "סבר"]) else
  if p = «rava» then decide ((words.drop 5).take 2 = ["כדדרש", "רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["אני", "חומה", "זו", "כנסת", "ישראל"]) ∧
    (exempt true true = true ∧ exempt false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 7 = ["ושדי", "כמגדלות", "אלו", "בתי", "כנסיות", "ובתי", "מדרשות"]) ∧
    (tower true s = true ∧ tower s true = true ∧ tower false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WallsAndTowersOfTorah
