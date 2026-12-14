import VerifiedTalmud.Catalog
/-! 84b:8–10. The first flag marks that he took it back from her, the second that he gave it to her again saying “here is your bill”. Only both together effect the divorce. Attributions: 1 Ḥizkiya (hizkiyah-b-hiyya), Rabbi Shimon ben Elazar; 2 Rabbi Yoḥanan, even Rabbi, since here the bill already disqualified her from the priesthood. Rabbi Shimon ben Elazar is written in abbreviation and is not linked. -/
namespace Talmud.TakingBackTheBillOfDivorce
open Catalog

def paragraph8 : List String := ["כיצד", "יעשה", "יטלנו", "הימנה", "וכו':", "מאן", "תנא", "אמר", "חזקיה", "ר\"ש", "בן", "אלעזר", "היא"]
def paragraph9 : List String := ["דתניא", "ר\"ש", "בן", "אלעזר", "אומר", "עד", "שיטלנו", "הימנה", "ויחזור", "ויתננו", "לה", "ויאמר", "לה", "הי", "גיטך"]
def paragraph10 : List String := ["ר'", "יוחנן", "אמר", "אפילו", "תימא", "רבי", "דילכון", "אמר", "שאני", "הכא", "הואיל", "וקנאתו", "ליפסל", "בו", "לכהונה:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev validDelivery (tookBack gaveAgain : Bool) : Bool := tookBack && gaveAgain
abbrev attribution (p : Person) : Nat := if p = «hizkiyah-b-hiyya» then 1 else if p = «rabbi-yochanan-b-napacha» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 7).take 2 = ["אמר", "חזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 3 = ["ר'", "יוחנן", "אמר"]) else
  false

theorem textualCase (t g : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 10 = ["עד", "שיטלנו", "הימנה", "ויחזור", "ויתננו", "לה", "ויאמר", "לה", "הי", "גיטך"]) ∧
    (validDelivery t g = true ↔ (t = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 4 = ["אפילו", "תימא", "רבי", "דילכון"]) ∧
    (attribution «hizkiyah-b-hiyya» = 1 ∧ attribution «rabbi-yochanan-b-napacha» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakingBackTheBillOfDivorce
