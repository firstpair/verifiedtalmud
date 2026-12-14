import VerifiedTalmud.Catalog
/-! 108b:14–15. Shmuel’s father states that the practice does not follow Rabbi Yose. The flag records that the offering was brought up on an altar, as in the verse about Noah. -/
namespace Talmud.NoahAltarRequirement
open Catalog

def paragraph14 : List String := ["ופליגי", "דאבוה", "דשמואל", "אלישנא", "קמא", "דעולא", "דאמר", "אבוה", "דשמואל", "כמאן", "מהדרינן", "פוקעין", "לגבי", "מזבח", "כמאן", "דלא", "כר'", "יוסי:"]
def paragraph15 : List String := ["ואינו", "חייב", "עד", "שיעלה", "כו':", "אמר", "רב", "הונא", "מאי", "טעמא", "דרבי", "יוסי", "דכתיב", "(בראשית", "ח,", "כ)", "ויבן", "נח", "מזבח", "לה'"]

def words : List String := paragraph14 ++ paragraph15
abbrev liable (onAltar : Bool) := onAltar
abbrev returned (followsYose : Bool) := !followsYose

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 1).take 2 = ["דאבוה", "דשמואל"]) else
  if p = «ulla» then decide ((words.drop 5).take 1 = ["דעולא"]) else
  if p = «rav-huna» then decide ((words.drop 25).take 1 = ["הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 28).take 2 = ["דרבי", "יוסי"]) else
  if p = «noah» then decide ((words.drop 35).take 1 = ["נח"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «noah» = true ∧
     (words.drop 9).take 5 = ["כמאן", "מהדרינן", "פוקעין", "לגבי", "מזבח"]) ∧
    (returned y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «noah» = true ∧
     (words.drop 34).take 3 = ["ויבן", "נח", "מזבח"]) ∧
    (liable a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NoahAltarRequirement
