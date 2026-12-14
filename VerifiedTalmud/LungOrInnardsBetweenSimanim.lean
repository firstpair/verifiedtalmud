import VerifiedTalmud.Catalog
/-! 32b:13–15. Organ 0 is the lung and organ 1 the innards. Rava distinguished between them; Rabbi Zeira objects that once the slaughter is valid despite signs of tereifa, the organ makes no difference. He himself asked about a perforation between the cutting of the first and second simanim, which is the same as Ilfa’s dilemma about a fetus extending its foreleg between them. The first flag marks an event between the simanim, the second an event after both; only the first leaves the question open. -/
namespace Talmud.LungOrInnardsBetweenSimanim
open Catalog

def paragraph13 : List String := ["מתקיף", "לה", "רבי", "זירא", "מאחר", "שנולדו", "בה", "סימני", "טרפה", "התרת", "מה", "לי", "בריאה", "מה", "לי", "בבני", "מעיים"]
def paragraph14 : List String := ["והדר", "ביה", "רבי", "זירא", "דבעי", "רבי", "זירא", "ניקבו", "בני", "מעיים", "בין", "סימן", "לסימן", "מהו", "מי", "מצטרף", "סימן", "ראשון", "לסימן", "שני", "לטהרה", "מידי", "נבלה", "או", "לא"]
def paragraph15 : List String := ["ואמרינן", "לאו", "היינו", "דבעי", "אילפא", "הוציא", "עובר", "את", "ידו", "בין", "סימן", "לסימן", "מהו"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev ravaPermits (organ : Nat) : Bool := organ == 0
abbrev zeiraPermits (organ : Nat) : Bool := true
abbrev openDilemma (betweenSimanim afterBoth : Bool) : Bool := betweenSimanim && !afterBoth

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רבי", "זירא"]) else
  if p = «ilfa» then decide ((words.drop 45).take 2 = ["דבעי", "אילפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 10).take 7 = ["מה", "לי", "בריאה", "מה", "לי", "בבני", "מעיים"]) ∧
    (zeiraPermits 0 = zeiraPermits 1 ∧ ravaPermits 0 ≠ ravaPermits 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 47).take 8 = ["הוציא", "עובר", "את", "ידו", "בין", "סימן", "לסימן", "מהו"]) ∧
    (openDilemma b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LungOrInnardsBetweenSimanim
