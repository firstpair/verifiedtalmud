import VerifiedTalmud.Catalog
/-! 28b:12–13. The flag marks the Second Temple, the number the month, Tammuz being the fourth. Jeremiah gives the ninth for the First Temple. The mishna’s seventeenth refers to the Second Temple, eight days later than the First. -/
namespace Talmud.WallsBreachedOnTheNinthAndSeventeenth
open Catalog

def paragraph12 : List String := ["הובקעה", "העיר", "בי\"ז", "הוה", "והכתיב", "(ירמיהו", "נב,", "ו)", "בחדש", "הרביעי", "בתשעה", "לחדש", "ויחזק", "הרעב", "בעיר", "וכתיב", "בתריה", "(ירמיהו", "נב,", "ז)", "ותבקע", "העיר", "וגו'"]
def paragraph13 : List String := ["אמר", "רבא", "לא", "קשיא", "כאן", "בראשונה", "כאן", "בשניה", "דתניא", "בראשונה", "הובקעה", "העיר", "בתשעה", "בתמוז", "בשניה", "בשבעה", "עשר", "בו:"]

def words : List String := paragraph12 ++ paragraph13
abbrev breachDay (secondTemple : Bool) (month : Nat) : Nat := if month = 4 then (if secondTemple then 17 else 9) else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["בחדש", "הרביעי", "בתשעה", "לחדש"]) ∧
    (breachDay false 4 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 37).take 3 = ["בשניה", "בשבעה", "עשר"]) ∧
    (breachDay true 4 = 17 ∧ breachDay true 4 - breachDay false 4 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WallsBreachedOnTheNinthAndSeventeenth
