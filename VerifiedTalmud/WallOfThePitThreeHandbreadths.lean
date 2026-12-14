import VerifiedTalmud.Catalog
/-! 17b:2–3. Abaye, or as some say Rav Yehuda, reads the mishna as measured from the wall of the other’s pit; the distance is three handbreadths. The flag marks that the sale named the walls; the number is the width in handbreadths the baraita requires. -/
namespace Talmud.WallOfThePitThreeHandbreadths
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "ואיתימא", "רב", "יהודה", "מכותל", "בורו", "שנינו"]
def paragraph3 : List String := ["וליתני", "אא\"כ", "הרחיק", "מבורו", "של", "חבירו", "ג'", "טפחים", "הא", "קמ\"ל", "דכותל", "בור", "שלשה", "טפחים", "נפקא", "מינה", "למקח", "וממכר", "כדתניא", "האומר", "לחבירו", "בור", "וכותליה", "אני", "מוכר", "לך", "צריך", "שיהא", "הכותל", "שלשה", "טפחים"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayDig (distFromWall : Nat) : Bool := decide (3 ≤ distFromWall)
abbrev wallSold (saidWalls : Bool) (width : Nat) : Nat := if saidWalls then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "ואיתימא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 4 = ["ואיתימא", "רב", "יהודה", "מכותל"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 3 = ["מכותל", "בורו", "שנינו"]) ∧
    (mayDig 3 = true ∧ mayDig 2 = false ∧ (mayDig d = true ↔ 3 ≤ d)) := by
  refine ⟨by decide, ?_⟩
  simp [mayDig]

theorem consequence (w : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 34).take 5 = ["צריך", "שיהא", "הכותל", "שלשה", "טפחים"]) ∧
    (wallSold true w = 3 ∧ wallSold false w = 0) := by
  refine ⟨by decide, ?_⟩
  simp [wallSold]

end Talmud.WallOfThePitThreeHandbreadths
