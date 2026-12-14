import VerifiedTalmud.Catalog
/-! 49b:15–16. The first flag marks the city, the second the later permission given for modesty. Rabbi Eliezer, Rabbi Yehoshua and Rabbi Akiva, the last written by abbreviation. -/
namespace Talmud.PalanquinAndTheDeathsOfTheSages
open Catalog

def paragraph15 : List String := ["בפולמוס", "האחרון", "גזרו", "שלא", "תצא", "כלה", "באפריון", "וכו'", "מ\"ט", "משום", "צניעותא"]
def paragraph16 : List String := ["משמת", "רבן", "יוחנן", "בטלה", "החכמה", "ת\"ר", "משמת", "רבי", "אליעזר", "נגנז", "ס\"ת", "משמת", "רבי", "יהושע", "בטלה", "עצה", "ומחשבה", "משמת", "ר\"ע", "בטלו", "זרועי", "תורה", "ונסתתמו", "מעיינות", "החכמה"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayRideInPalanquin (insideCity permittedByLaterSages : Bool) := !insideCity || permittedByLaterSages

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 12).take 2 = ["רבן", "יוחנן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 23).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 7 = ["בפולמוס", "האחרון", "גזרו", "שלא", "תצא", "כלה", "באפריון"]) ∧
    (mayRideInPalanquin true false = false ∧ mayRideInPalanquin true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e y a : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 22).take 6 = ["משמת", "רבי", "יהושע", "בטלה", "עצה", "ומחשבה"]) ∧
    (e = 1 → y = 1 → a = 1 → e + y + a = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PalanquinAndTheDeathsOfTheSages
