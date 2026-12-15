import VerifiedTalmud.Catalog
/-! 86a:12–13. The first flag marks a window level with the courtyard floor, the second a wall top level with it. A window at floor level is inside without further ado. At the low wall (bar shura), whose top is level with the courtyard floor; Rabbi Aḥa, or some say Rabbi Ḥanina, reads “rampart and wall” as wall and low wall. Plain Rabbi Ḥanina is rabbi-chanina-b-chama; Rabbi Aḥa is left unnamed because the catalog entry mixes the Babylonian Rav Aḥa with him. -/
namespace Talmud.ThicknessOfTheWallInside
open Catalog

def paragraph12 : List String := ["תנן", "החלונות", "ועובי", "החומה", "כלפנים", "בשלמא", "החלונות", "משכחת", "לה", "דשויה", "לקרקע", "עזרה", "אלא", "עובי", "החומה", "היכי", "משכחת", "לה"]
def paragraph13 : List String := ["משכחת", "לה", "בבר", "שורא", "דכתיב", "(איכה", "ב,", "ח)", "ויאבל", "חיל", "וחומה", "ואמר", "רבי", "אחא", "ואיתימא", "רבי", "חנינא", "שורא", "ובר", "שורא:"]

def words : List String := paragraph12 ++ paragraph13
abbrev countsInside (window lowWallLevel : Bool) : Bool := window || lowWallLevel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 33).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 5).take 7 = ["בשלמא", "החלונות", "משכחת", "לה", "דשויה", "לקרקע", "עזרה"]) ∧
    (countsInside true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 18).take 4 = ["משכחת", "לה", "בבר", "שורא"]) ∧
    (countsInside false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ThicknessOfTheWallInside
