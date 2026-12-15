import VerifiedTalmud.Catalog
/-! 78b:7–9. The first flag marks that we follow Reish Lakish rather than Rabbi Yoḥanan; then the loaves are consecrated only if they are inside the courtyard, whatever their place relative to the wall of Beit Pagei. Following Rabbi Yoḥanan, the loaves are consecrated whenever they are within the wall of Beit Pagei, even outside the courtyard; outside that wall they are not, as the baraita teaches. -/
namespace Talmud.ThanksgivingLoavesInsideOrOutsideBeitPagei
open Catalog

def paragraph7 : List String := ["צריכא", "דאי", "איתמר", "בההיא", "בההיא", "קא", "אמר", "ר'", "יוחנן", "דכל", "היכא", "דאיתיה", "באיסורא", "קאי", "אבל", "לענין", "מקדש", "לחם", "אימא", "מודי", "ליה", "לריש", "לקיש", "דאי", "איתיה", "בפנים", "קדוש", "אבראי", "לא", "קדוש"]
def paragraph8 : List String := ["ואי", "איתמר", "בהא", "בהא", "קאמר", "ריש", "לקיש", "אבל", "בהך", "אימא", "מודה", "ליה", "לרבי", "יוחנן", "צריכא"]
def paragraph9 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "השוחט", "את", "התודה", "לפנים", "ולחמה", "חוץ", "לחומת", "בית", "פאגי", "לא", "קדש", "הלחם:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev loavesConsecrated (followYochanan inCourt withinBeitPagei : Bool) : Bool := if followYochanan then withinBeitPagei else inCourt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 21).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 7 = ["דאי", "איתיה", "בפנים", "קדוש", "אבראי", "לא", "קדוש"]) ∧
    (loavesConsecrated false c b = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (c b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 54).take 6 = ["חוץ", "לחומת", "בית", "פאגי", "לא", "קדש"]) ∧
    (loavesConsecrated true c b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.ThanksgivingLoavesInsideOrOutsideBeitPagei
