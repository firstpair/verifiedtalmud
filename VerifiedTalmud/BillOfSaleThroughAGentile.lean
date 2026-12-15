import VerifiedTalmud.Catalog
/-! 80b:15. First flag: a gentile is told to write it; second: it is for settling Eretz Yisrael. Following Rava, the rabbis did not extend their decree to this case. First flag: the act is asking a gentile; second: it is itself a Torah labor done by the Jew. Asking a gentile is only a rabbinic prohibition (שבות), which the rabbis could waive. -/
namespace Talmud.BillOfSaleThroughAGentile
open Catalog

def words : List String := ["אלא", "כדאמר", "רבא", "התם", "אומר", "לנכרי", "ועושה", "ה\"נ", "אומר", "לנכרי", "ועושה", "ואע\"ג", "דאמירה", "לנכרי", "שבות", "היא", "משום", "ישוב", "ארץ", "ישראל", "לא", "גזרו", "ביה", "רבנן"]

abbrev mayHaveWritten (throughGentile forSettlingTheLand : Bool) : Bool := throughGentile && forSettlingTheLand
abbrev rabbinicOnly (askingGentile : Bool) (torahLabor : Bool) : Bool := askingGentile && !torahLabor

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["משום", "ישוב", "ארץ", "ישראל", "לא", "גזרו", "ביה", "רבנן"]) ∧
    (mayHaveWritten true true = true ∧ mayHaveWritten false s = false ∧ mayHaveWritten true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["ואע\"ג", "דאמירה", "לנכרי", "שבות", "היא"]) ∧
    (rabbinicOnly true false = true ∧ rabbinicOnly a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BillOfSaleThroughAGentile
