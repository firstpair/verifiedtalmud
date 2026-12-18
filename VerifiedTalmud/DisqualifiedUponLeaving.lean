import VerifiedTalmud.Catalog
/-! 104b:16. Rabbi Yirmeya bar Abba states the dilemma at 104b:14. Number the readings: 0 for leaving the courtyard early, 1 for impurity, 2 for remaining overnight. The Gemara reads the disqualification as impurity or remaining overnight. -/
namespace Talmud.DisqualifiedUponLeaving
open Catalog

def words : List String := ["ת\"ש", "דתני", "לוי", "שאירע", "בו", "פסול", "ביציאתו", "מאי", "לאו", "פסול", "יציאה", "לא", "פסול", "טומאה", "ופסול", "לינה"]

def context104bp16 : List String := ["ת\"ש", "דתני", "לוי", "שאירע", "בו", "פסול", "ביציאתו", "מאי", "לאו", "פסול", "יציאה", "לא", "פסול", "טומאה", "ופסול", "לינה"]
def context104bp14 : List String := ["מאי", "קמיבעיא", "ליה", "א\"ר", "ירמיה", "בר", "אבא", "אליבא", "דמ\"ד", "עדיין", "לא", "הגיע", "זמנו", "לצאת"]
abbrev resolves2185 (meaning : Nat) : Prop := meaning = 0
def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((context104bp16.drop 2).take 1 = ["לוי"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((context104bp14.drop 4).take 3 = ["ירמיה", "בר", "אבא"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 0).take 7 = ["ת\"ש", "דתני", "לוי", "שאירע", "בו", "פסול", "ביציאתו"]) ∧
    (resolves2185 m ↔ m = 0) := by
  refine ⟨by decide, ?_⟩
  unfold resolves2185
  omega

theorem consequence (m : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 11).take 5 = ["לא", "פסול", "טומאה", "ופסול", "לינה"]) ∧
    (m ≤ 2 → (¬ resolves2185 m ↔ m = 1 ∨ m = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold resolves2185
  omega

end Talmud.DisqualifiedUponLeaving
