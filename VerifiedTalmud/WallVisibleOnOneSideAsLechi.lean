import VerifiedTalmud.Catalog
/-! 9b:4–5. It must be visible from inside; the first flag, visibility outside, does not help. Visible from inside and flush outside is a lechi whatever the outside looks like. -/
namespace Talmud.WallVisibleOnOneSideAsLechi
open Catalog

def paragraph4 : List String := ["מידי", "הוא", "טעמא", "אלא", "לר'", "יוחנן", "הא", "כי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "נראה", "מבחוץ", "ושוה", "מבפנים", "אינו", "נידון", "משום", "לחי"]
def paragraph5 : List String := ["איתמר", "נראה", "מבפנים", "ושוה", "מבחוץ", "נידון", "משום", "לחי", "נראה", "מבחוץ", "ושוה", "מבפנים", "רבי", "חייא", "ורבי", "שמעון", "ב\"ר", "חד", "אמר", "נידון", "משום", "לחי", "וחד", "אמר", "אינו", "נידון", "משום", "לחי"]

def words : List String := paragraph4 ++ paragraph5
abbrev lechiYochanan (visibleOutside visibleInside : Bool) := visibleInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 3 = ["יוחנן", "נראה", "מבחוץ"]) else
  if p = «ravin» then decide ((words.drop 7).take 3 = ["כי", "אתא", "רבין"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 33).take 3 = ["רבי", "חייא", "ורבי"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 35).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 13).take 8 = ["נראה", "מבחוץ", "ושוה", "מבפנים", "אינו", "נידון", "משום", "לחי"]) ∧
    (lechiYochanan o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 22).take 7 = ["נראה", "מבפנים", "ושוה", "מבחוץ", "נידון", "משום", "לחי"]) ∧
    (lechiYochanan o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WallVisibleOnOneSideAsLechi
