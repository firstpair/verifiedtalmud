import VerifiedTalmud.Catalog
/-! 26a:1–2. Rav Pappa and Rav Huna son of Rav Yehoshua went and took them up behind him. Value 1 stands for the wall and 0 for the dwellings. Ravina, who objects, is not linked. -/
namespace Talmud.NewTownMeasuredFromHouses
open Catalog

def paragraph1 : List String := ["שלפינהו", "אזל", "רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "נקטינהו", "מבתריה"]
def paragraph2 : List String := ["למחר", "איתיביה", "רבינא", "לרבא", "עיר", "חדשה", "מודדין", "לה", "מישיבתה", "וישנה", "מחומתה"]

def words : List String := paragraph1 ++ paragraph2
abbrev gathered (p : Person) : Bool := if p = «rav-pappa» then true else if p = «rav-huna-b-r-yehoshua» then true else false
abbrev measuredFrom (old : Bool) : Nat := if old then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 4).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 2 = ["נקטינהו", "מבתריה"]) ∧
    (gathered «rav-pappa» = true ∧ gathered «rav-huna-b-r-yehoshua» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["עיר", "חדשה", "מודדין", "לה", "מישיבתה", "וישנה", "מחומתה"]) ∧
    (measuredFrom o = 1 ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.NewTownMeasuredFromHouses
