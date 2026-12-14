import VerifiedTalmud.Catalog
/-! 79a:5–6. Rabbi Elazar (rabbi-elazar-b-pedat): neither mitzvot nor prohibitions nullify each other, so of the two kinds none nullifies (0). The first flag marks Hillel’s view that mitzvot do not nullify each other, the second that they are eaten together. Hillel wrapped them together, “with matzot and bitter herbs they shall eat it” (Numbers 9:11). -/
namespace Talmud.MitzvotDoNotNullifyEachOther
open Catalog

def paragraph5 : List String := ["ופליגא", "דרבי", "אלעזר", "דאמר", "רבי", "אלעזר", "כשם", "שאין", "מצות", "מבטלות", "זו", "את", "זו", "כך", "אין", "איסורין", "מבטלין", "זו", "את", "זו"]
def paragraph6 : List String := ["מאן", "שמעת", "ליה", "דאמר", "אין", "מצות", "מבטלות", "זו", "את", "זו", "הלל", "היא", "דתניא", "אמרו", "עליו", "על", "הלל", "הזקן", "שהיה", "כורכן", "בבת", "אחת", "ואוכלן", "משום", "שנאמר", "(במדבר", "ט,", "יא)", "על", "מצות", "ומרורים", "יאכלוהו"]

def words : List String := paragraph5 ++ paragraph6
abbrev wrappedTogether (hillelView sameMeal : Bool) : Bool := hillelView && sameMeal
abbrev nullifyingKinds (p : Person) : Nat := if p = «rabbi-elazar-b-pedat» then 0 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 3 = ["דאמר", "רבי", "אלעזר"]) else
  if p = «hillel» then decide ((words.drop 35).take 3 = ["על", "הלל", "הזקן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 6).take 14 = ["כשם", "שאין", "מצות", "מבטלות", "זו", "את", "זו", "כך", "אין", "איסורין", "מבטלין", "זו", "את", "זו"]) ∧
    (nullifyingKinds «rabbi-elazar-b-pedat» = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 38).take 5 = ["שהיה", "כורכן", "בבת", "אחת", "ואוכלן"]) ∧
    (wrappedTogether h s = true ↔ (h = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.MitzvotDoNotNullifyEachOther
