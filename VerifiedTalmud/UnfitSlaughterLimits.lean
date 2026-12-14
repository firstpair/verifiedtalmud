import VerifiedTalmud.Catalog
/-! 85b:1–2. Matter 1 is permitting the meat, matter 2 removing carcass impurity; in other matters the first flag gives Rabbi Meir’s view that it counts as slaughter. The Gemara calls Rabbi Meir’s concession obvious: slaughter never permits a tereifa. -/
namespace Talmud.UnfitSlaughterLimits
open Catalog

def paragraph1 : List String := ["לא", "לכל", "אמר", "ר'", "מאיר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה", "מודה", "ר\"מ", "שאין", "מתירתה", "באכילה", "ולא", "לכל", "אמר", "ר\"ש", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה", "מודה", "רבי", "שמעון", "שמטהרתה", "מידי", "נבלה"]
def paragraph2 : List String := ["אמר", "מר", "לא", "לכל", "א\"ר", "מאיר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה", "מודה", "רבי", "מאיר", "שאין", "מתירתה", "באכילה", "פשיטא", "טרפה", "בשחיטה", "מי", "מישתריא"]

def words : List String := paragraph1 ++ paragraph2
abbrev effective (meir : Bool) (matter : Nat) := if matter = 1 then false else if matter = 2 then true else meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 2 = ["מאיר", "שחיטה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 3 = ["מודה", "רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 3 = ["שאין", "מתירתה", "באכילה"] ∧
     (words.drop 28).take 3 = ["שמטהרתה", "מידי", "נבלה"]) ∧
    (effective true 1 = false ∧ effective false 2 = true ∧ effective true 3 = true ∧ effective false 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 48).take 5 = ["פשיטא", "טרפה", "בשחיטה", "מי", "מישתריא"]) ∧
    (effective m 1 = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.UnfitSlaughterLimits
