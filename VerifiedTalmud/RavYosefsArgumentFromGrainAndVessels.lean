import VerifiedTalmud.Catalog
/-! 8a:2–4. In Rav Yosef’s proposed reading an appraised equivalent of one peruta passes the test just as money does. Below one peruta both fail. At sufficient value this argument distinguishes goods with no fixed valuation. The next paragraph offers a competing reading. -/
namespace Talmud.RavYosefsArgumentFromGrainAndVessels
open Catalog

def paragraph2 : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דתניא", "(ויקרא", "כה,", "נא)", "מכסף", "מקנתו", "בכסף", "הוא", "נקנה", "ואינו", "נקנה", "בתבואה", "וכלים"]
def paragraph3 : List String := ["האי", "תבואה", "וכלים", "היכי", "דמי", "אילימא", "דלא", "מקנו", "בהו", "כלל", "(ויקרא", "כה,", "נא)", "ישיב", "גאולתו", "אמר", "רחמנא", "לרבות", "שוה", "כסף", "ככסף"]
def paragraph4 : List String := ["ואי", "דלית", "בהו", "שוה", "פרוטה", "מאי", "איריא", "תבואה", "וכלים", "אפי'", "כסף", "נמי", "אלא", "לאו", "דאית", "בהו", "שוה", "פרוטה", "וכיון", "דלא", "קייצי", "לא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev usable118 (perutot : Nat) (money priced : Bool) := 1 ≤ perutot ∧ (money || priced) = true

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "יוסף"] ∧
     (words.drop 12).take 7 = ["בכסף", "הוא", "נקנה", "ואינו", "נקנה", "בתבואה", "וכלים"] ∧
     (words.drop 36).take 4 = ["לרבות", "שוה", "כסף", "ככסף"]) ∧
    (usable118 1 m true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Nat) (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 40).take 5 = ["ואי", "דלית", "בהו", "שוה", "פרוטה"] ∧
     (words.drop 52).take 10 = ["אלא", "לאו", "דאית", "בהו", "שוה", "פרוטה", "וכיון", "דלא", "קייצי", "לא"]) ∧
    ((usable118 n true false ∧ ¬ usable118 n false p) ↔ 1 ≤ n ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> simp [usable118] <;> omega

end Talmud.RavYosefsArgumentFromGrainAndVessels
