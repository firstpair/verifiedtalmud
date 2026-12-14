import VerifiedTalmud.Catalog
/-! 19b:4–5. One spoke of doubtful spittle and the other of doubtful vessels; the paragraph does not say which. Rabbi Elazar, paired with an amora, is taken as ben Pedat. Rav Yehuda in Rav’s name gives the first case; Rabbi Yose son of Rabbi Avin gives the cow that came muzzled from outside Jerusalem. -/
namespace Talmud.DoubtfulSpittleAndVessels
open Catalog

def paragraph4 : List String := ["האי", "מחט", "מאי", "עבידתיה", "אי", "נימא", "ספק", "מחט", "והא", "איתמר", "ר'", "אלעזר", "ור'", "יוסי", "בר'", "חנינא", "חד", "אמר", "לא", "גזרו", "על", "ספק", "הרוקין", "שבירושלים", "וחד", "אמר", "לא", "גזרו", "על", "ספק", "הכלים", "שבירושלים"]
def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "כגון", "שאבדה", "לו", "מחט", "טמא", "מת", "והכירה", "בבשר", "ר'", "יוסי", "ברבי", "אבין", "אמר", "כגון", "שהיתה", "פרה", "חסומה", "ובאה", "מחוץ", "לירושלים:"]

def words : List String := paragraph4 ++ paragraph5
abbrev split (a b : Bool) := a != b
abbrev certainlyImpure (lostNeedleRecognized muzzledCowFromOutside : Bool) := lostNeedleRecognized || muzzledCowFromOutside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 11).take 1 = ["אלעזר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 13).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 33).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 35).take 3 = ["אמר", "רב", "כגון"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 46).take 3 = ["יוסי", "ברבי", "אבין"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 24).take 8 = ["וחד", "אמר", "לא", "גזרו", "על", "ספק", "הכלים", "שבירושלים"]) ∧
    (split a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 38).take 7 = ["שאבדה", "לו", "מחט", "טמא", "מת", "והכירה", "בבשר"]) ∧
    (certainlyImpure a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DoubtfulSpittleAndVessels
