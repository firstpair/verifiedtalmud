import VerifiedTalmud.Catalog
/-! 80b:4–5. They must tell him by which death he will be killed; on his view the wood-gatherer was a one-time ruling (first flag false), so the kind must be specified. Rabbi Yirmeya sets the case where they warned without specifying. He derives from the wood-gatherer, who was not told his death; that precedent binds (first flag), so the kind need not be specified. -/
namespace Talmud.ForewarnedOfWhichDeath
open Catalog

def paragraph4 : List String := ["א\"ר", "ירמיה", "הכא", "במאי", "עסקינן", "כגון", "שהתרו", "בו", "סתם", "והאי", "תנא", "הוא", "דתניא", "ושאר", "חייבי", "מיתות", "שבתורה", "אין", "ממיתין", "אותן", "אלא", "בעדה", "ועדים", "והתראה", "ועד", "שיודיעוהו", "שהוא", "חייב", "מיתת", "ב\"ד", "רבי", "יהודה", "אומר", "עד", "שיודיעוהו", "באיזה", "מיתה", "הוא", "נהרג"]
def paragraph5 : List String := ["ת\"ק", "יליף", "ממקושש", "ורבי", "יהודה", "אומר", "מקושש", "הוראת", "שעה", "היתה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev specifyKind (gathererBinding yirmeyaCase : Bool) := !gathererBinding

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["ירמיה", "הכא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 4 = ["רבי", "יהודה", "אומר", "עד"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 6 = ["עד", "שיודיעוהו", "באיזה", "מיתה", "הוא", "נהרג"]) ∧
    (specifyKind false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 7 = ["ממקושש", "ורבי", "יהודה", "אומר", "מקושש", "הוראת", "שעה"]) ∧
    (specifyKind true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ForewarnedOfWhichDeath
