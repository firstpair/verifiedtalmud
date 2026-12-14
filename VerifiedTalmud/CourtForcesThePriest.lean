import VerifiedTalmud.Catalog
/-! 88b:5–7. The flags record that she married one of her own witnesses, that she says she is certain, and that the prohibition is one of priesthood. A priest is forced in every case. If she married one of her witnesses and says she is certain, she is not removed; this answer follows Rabbi Menaḥem son of Rabbi Yosei. -/
namespace Talmud.CourtForcesThePriest
open Catalog

def paragraph5 : List String := ["מתיב", "רבא", "מנין", "שאם", "לא", "רצה", "דפנו", "ת\"ל", "(ויקרא", "כא,", "ח)", "וקדשתו", "בעל", "כרחו"]
def paragraph6 : List String := ["היכי", "דמי", "אילימא", "דלא", "ניסת", "לאחד", "מעדיה", "ולא", "קאמרה", "ברי", "לי", "צריכא", "למימר", "דדפנו", "אלא", "לאו", "דניסת", "לאחד", "מעדיה", "וקאמרה", "ברי", "לי", "וקתני", "דפנו", "אלמא", "מפקינן", "לה", "מיניה"]
def paragraph7 : List String := ["איסור", "כהונה", "שאני", "ואיבעית", "אימא", "מאי", "דפנו", "דפנו", "בעדים", "ואבעית", "אימא", "כשבאו", "עדים", "ואח\"כ", "ניסת", "ור'", "מנחם", "בר'", "יוסי", "היא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev courtForces (marriedWitness saysCertain priesthood : Bool) := priesthood || !(marriedWitness && saysCertain)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["מתיב", "רבא"]) else
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 58).take 1 = ["מנחם"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 11).take 3 = ["וקדשתו", "בעל", "כרחו"]) ∧
    (courtForces m c true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 42).take 3 = ["איסור", "כהונה", "שאני"]) ∧
    (courtForces true true false = false ∧ courtForces false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtForcesThePriest
