import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26a:8–9. The second flag marks the initial supposition, which the teaching rejects. The derivation reads the verse about the fat without any mention of meat. -/
namespace Talmud.FatWithoutMeat
open Catalog

def paragraph8 : List String := ["מנחה", "מאי", "עבידתה", "אמר", "רב", "פפא", "מנחת", "נסכים", "ס\"ד", "הואיל", "ובהדי", "זבח", "קא", "אתיא", "כגופיה", "דזיבחא", "דמיא", "קמ\"ל"]
def paragraph9 : List String := ["מנהני", "מילי", "אמר", "רבי", "יוחנן", "משום", "רבי", "ישמעאל", "ומטו", "בה", "משום", "רבי", "יהושע", "בן", "חנניא", "אמר", "קרא", "(ויקרא", "יז,", "ו)", "והקטיר", "החלב", "לריח", "ניחוח", "לה'", "חלב", "ואע\"פ", "שאין", "בשר"]

def words : List String := paragraph8 ++ paragraph9
abbrev likeTheSacrifice (comesWithIt firstThought : Bool) := comesWithIt && firstThought
abbrev burned (fat _meat : Bool) := fat

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 29).take 4 = ["רבי", "יהושע", "בן", "חנניא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((paragraph9.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (c : Bool) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 14).take 3 = ["כגופיה", "דזיבחא", "דמיא"]) ∧
    (likeTheSacrifice c false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 45).take 2 = ["שאין", "בשר"]) ∧
    (burned true m = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FatWithoutMeat
