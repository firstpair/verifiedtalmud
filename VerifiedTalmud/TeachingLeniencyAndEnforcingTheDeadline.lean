import VerifiedTalmud.Catalog
/-! 74b:3–4. In the discussion of Rav Yehuda at 74b:2 the preference is to display Rabbi’s leniency. The weights encode precedence alone. In the separate payment case assume eventual payment and count days starting with one. -/
namespace Talmud.TeachingLeniencyAndEnforcingTheDeadline
open Catalog

def paragraph3 : List String := ["וליפלגו", "בעל", "מנת", "ולהודיעך", "כחן", "דרבנן", "כח", "דהיתירא", "עדיף", "ליה:"]
def paragraph4 : List String := ["על", "מנת", "שתתני", "לי", "מכאן", "ועד", "שלשים", "יום", "וכו':", "פשיטא", "מהו", "דתימא", "קפידיה", "לאו", "קפידא", "ולזרזה", "קאתי", "קא", "משמע", "לן:"]

def words : List String := paragraph3 ++ paragraph4
def context74bp2 : List String := ["ולרב", "יהודה", "דאמר", "בעל", "מנת", "פליגי", "אדמיפלגי", "במהיום", "ולאחר", "מיתה", "ליפלגי", "בעל", "מנת", "להודיעך", "כחו", "דרבי"]
abbrev preferred2055 (lenient broad : Bool) : Nat := (if lenient then 2 else 0) + (if broad then 1 else 0)
abbrev meets2055 (day : Nat) := day ≤ 30
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context74bp2.drop 0).take 2 = ["ולרב", "יהודה"]) else
  if p = «rabi» then decide ((context74bp2.drop 15).take 1 = ["דרבי"]) else
  false

theorem textualCase (b c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 3).take 7 = ["ולהודיעך", "כחן", "דרבנן", "כח", "דהיתירא", "עדיף", "ליה:"]) ∧
    (preferred2055 true b > preferred2055 false c) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence (d : Nat) :
    ((words.drop 14).take 4 = ["מכאן", "ועד", "שלשים", "יום"] ∧
     (words.drop 22).take 8 = ["קפידיה", "לאו", "קפידא", "ולזרזה", "קאתי", "קא", "משמע", "לן:"]) ∧
    (¬ meets2055 d ↔ 31 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold meets2055
  omega

end Talmud.TeachingLeniencyAndEnforcingTheDeadline
