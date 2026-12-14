import VerifiedTalmud.Catalog
/-! 15a:13–14. The flags record that the priest sprinkled and that he was still fit when the blood arrived. Both are needed on the reading that the verse requires sprinkling and placing. The claim says there is no dispute about conveying over a long distance. Their objection is that the dispute concerns exactly that case. -/
namespace Talmud.SprinkleAndPlaceBoth
open Catalog

def paragraph13 : List String := ["דהא", "בעא", "מיניה", "רבי", "ירמיה", "מרבי", "זירא", "היה", "מזה", "ונקטעה", "ידו", "של", "מזה", "עד", "שלא", "הגיע", "דם", "לאויר", "המזבח", "מהו", "וא\"ל", "[פסולה", "מ\"ט]", "והזה", "ונתן", "בעינן"]
def paragraph14 : List String := ["כי", "אתו", "רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "מבי", "רב", "אמרי", "היינו", "חוכא", "ובהולכה", "רבתי", "לא", "פליגי", "והא", "כי", "פליגי", "בהולכה", "רבתי", "פליגי"]

def words : List String := paragraph13 ++ paragraph14
abbrev valid (sprinkled placed : Bool) := sprinkled && placed
abbrev claimHolds (disputeInLong : Bool) := !disputeInLong

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 4).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 6).take 1 = ["זירא"]) else
  if p = «rav-pappa» then decide ((words.drop 29).take 1 = ["פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 31).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 7).take 12 = ["היה", "מזה", "ונקטעה", "ידו", "של", "מזה", "עד", "שלא", "הגיע", "דם", "לאויר", "המזבח"] ∧
     (words.drop 23).take 3 = ["והזה", "ונתן", "בעינן"]) ∧
    (valid a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 40).take 4 = ["ובהולכה", "רבתי", "לא", "פליגי"] ∧
     (words.drop 44).take 6 = ["והא", "כי", "פליגי", "בהולכה", "רבתי", "פליגי"]) ∧
    (claimHolds d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SprinkleAndPlaceBoth
