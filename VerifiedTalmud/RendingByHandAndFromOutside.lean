import VerifiedTalmud.Catalog
/-! 22b:17–18. The first flag marks a parent; for others he may rend with a hand or a tool. For a parent the outer garment is rent; Rav Ḥisda says the same for the Nasi. -/
namespace Talmud.RendingByHandAndFromOutside
open Catalog

def paragraph17 : List String := ["כי", "אתא", "רבין", "א\"ר", "יוחנן", "על", "כל", "המתים", "רצה", "קורע", "ביד", "רצה", "קורע", "בכלי", "על", "אביו", "ועל", "אמו", "ביד"]
def paragraph18 : List String := ["וא\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "על", "כל", "המתים", "כולן", "מבפנים", "על", "אביו", "ועל", "אמו", "קורע", "מבחוץ", "אמר", "רב", "חסדא", "וכן", "לנשיא"]

def words : List String := paragraph17 ++ paragraph18
abbrev mustRendByHand (parent byHand : Bool) := !parent || byHand
abbrev rendOutside (parent nasi : Bool) := parent || nasi

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 20).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rav-chisda» then decide ((words.drop 37).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 14).take 5 = ["על", "אביו", "ועל", "אמו", "ביד"]) ∧
    (mustRendByHand true h = h ∧ mustRendByHand false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 30).take 6 = ["על", "אביו", "ועל", "אמו", "קורע", "מבחוץ"]) ∧
    (rendOutside true false = true ∧ rendOutside false true = true ∧ rendOutside false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RendingByHandAndFromOutside
