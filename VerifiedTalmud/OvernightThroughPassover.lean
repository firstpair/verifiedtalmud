import VerifiedTalmud.Catalog
/-! 17a:9, 17a:10. Separate the inference of overnight lodging for Sukkot from Rabbi Elazar’s report in Rabbi Oshaya’s name of a seven-day compensation period for Shavuot. The lodging inference adds no day to that period. The answer on the facing page invokes departure in the morning. In a time line with the previous night before that boundary, earlier departure fails and departure at the boundary succeeds. -/
namespace Talmud.OvernightThroughPassover
open Catalog

def paragraph9 : List String := ["אלא", "למאי", "הלכתא", "כתביה", "רחמנא", "לחג", "הסוכות", "לאקושי", "לחג", "המצות", "מה", "חג", "המצות", "טעון", "לינה", "אף", "חג", "הסוכות", "טעון", "לינה"]
def paragraph10 : List String := ["והתם", "מנלן"]

def words : List String := paragraph9 ++ paragraph10
def context17ap5 : List String := ["גמ׳", "א\"ר", "אלעזר", "א\"ר", "אושעיא", "מניין", "לעצרת", "שיש", "לה", "תשלומין", "כל", "שבעה", "שנאמר", "(דברים", "טז,", "טז)", "בחג", "המצות", "ובחג", "השבועות", "ובחג", "הסוכות", "מקיש", "חג", "השבועות", "לחג", "המצות", "מה", "חג", "המצות", "יש", "לה", "תשלומין", "כל", "שבעה", "אף", "חג", "השבועות", "יש", "לה", "תשלומין", "כל", "שבעה"]
def context17ap8 : List String := ["תפשת", "מרובה", "לא", "תפשת", "תפשת", "מועט", "תפשת"]
def context17bp1 : List String := ["דכתיב", "(דברים", "טז,", "ז)", "ופנית", "בבקר", "והלכת", "לאהליך"]
def conclusions (passoverNight : Bool) (passoverDays sukkotDays : Nat) := (passoverNight,min passoverDays sukkotDays)
def leave (morning t : Nat) := decide (morning ≤ t)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context17ap5.drop 1).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((context17ap5.drop 3).take 2 = ["א\"ר", "אושעיא"]) else
  false

theorem twoUses  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 10).take 10 = ["מה", "חג", "המצות", "טעון", "לינה", "אף", "חג", "הסוכות", "טעון", "לינה"]) ∧
    (((context17ap8.drop 4).take 3 = ["תפשת", "מועט", "תפשת"]) ∧ ((conclusions true 7 8).1 = true ∧ (conclusions true 7 8).2 = 7)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem source (night morning : Nat) :
    ((words.drop 20).take 2 = ["והתם", "מנלן"]) ∧
    (((context17bp1.drop 4).take 4 = ["ופנית", "בבקר", "והלכת", "לאהליך"]) ∧ (night < morning → leave morning night = false ∧ leave morning morning = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [leave]

end Talmud.OvernightThroughPassover
