import VerifiedTalmud.Catalog
/-! 3b:2. The flags are the three fears the Gemara offers in turn: of the night, of David, of the mountain. Any one makes riding the normal way to sit. Even without fear of the night or of David, fear of the mountain suffices; only with no fear at all would the word be unexplained. -/
namespace Talmud.AbigailRidingByNight
open Catalog

def words : List String := ["והכתיב", "(שמואל", "א", "כה,", "כ)", "והיא", "רוכבת", "על", "החמור", "התם", "משום", "ביעתותא", "דליליא", "אורחא", "הוא", "ואיבעית", "אימא", "משום", "ביעתותא", "דליליא", "ליכא", "משום", "ביעתותא", "דדוד", "איכא", "ואיבעית", "אימא", "ביעתותא", "דדוד", "נמי", "ליכא", "משום", "ביעתותא", "דהר", "איכא"]

abbrev rides (nightFear davidFear mountainFear : Bool) : Bool := nightFear || davidFear || mountainFear

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 23).take 1 = ["דדוד"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     (words.drop 10).take 5 = ["משום", "ביעתותא", "דליליא", "אורחא", "הוא"]) ∧
    (rides true false false = true ∧ rides false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 31).take 4 = ["משום", "ביעתותא", "דהר", "איכא"]) ∧
    (rides a b c = false ↔ (a = false ∧ b = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.AbigailRidingByNight
