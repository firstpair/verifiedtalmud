import VerifiedTalmud.Catalog
/-! 66a:6–7. Count in dinars. The flag marks spittle that reached the person and not only his garment. Rava bar Rav Ḥanan, who raises the difficulty, and Ravina are not linked. -/
namespace Talmud.SpittingOnAGarment
open Catalog

def paragraph6 : List String := ["וכי", "תימא", "הכי", "נמי", "והתנן", "רקק", "והגיע", "בו", "הרוק", "ופרע", "ראש", "האשה", "והעביר", "טליתו", "ממנו", "חייב", "ליתן", "לו", "ארבע", "מאות", "זוז", "ואמר", "רב", "פפא", "לא", "שנו", "אלא", "בו", "אבל", "בבגדו", "פטור", "בבגדו", "לית", "ליה", "זילותא", "אשתו", "אית", "לה", "זילותא"]
def paragraph7 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "אלא", "מעתה", "בייש", "עני", "בן", "טובים", "דאית", "להו", "זילותא", "לכולהו", "בני", "משפחה", "ה\"נ", "דבעי", "למיתן", "להו", "בושת", "לכל", "בני", "משפחה", "א\"ל", "התם", "לאו", "גופייהו", "הכא", "אשתו", "גופיה", "הואי:"]

def words : List String := paragraph6 ++ paragraph7
abbrev liable (onHisBody : Bool) := onHisBody

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 21).take 3 = ["ואמר", "רב", "פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 42).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (fine : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 6 = ["חייב", "ליתן", "לו", "ארבע", "מאות", "זוז"]) ∧
    (fine = 400 → fine / 100 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 7 = ["לא", "שנו", "אלא", "בו", "אבל", "בבגדו", "פטור"]) ∧
    (liable b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SpittingOnAGarment
