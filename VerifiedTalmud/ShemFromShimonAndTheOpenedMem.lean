import VerifiedTalmud.Catalog
/-! 103b:12. First flag: he wrote “Shem”; second: he intended part of “Shimon”. Rabbi Yehuda (the Tanna rabbi-yehudah-b-ilai) holds him liable for a small name from a great name. First flag: a closed final mem was written open; second: Rav Ḥisda’s inference holds. Since Shimon’s open mem counts toward Shem’s closed one, a closed letter made open is valid. -/
namespace Talmud.ShemFromShimonAndTheOpenedMem
open Catalog

def words : List String := ["א\"ר", "יהודה", "מצינו", "שם", "קטן", "משם", "גדול:", "מי", "דמי", "מ\"ם", "דשם", "סתום", "מ\"ם", "דשמעון", "פתוח", "אמר", "רב", "חסדא", "זאת", "אומרת", "סתום", "ועשאו", "פתוח", "כשר"]

abbrev liableSmallName (wroteShem fromShimon : Bool) : Bool := wroteShem && fromShimon
abbrev validScroll (closedWrittenOpen hisdaRule : Bool) : Bool := !closedWrittenOpen || hisdaRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «rav-chisda» then decide ((words.drop 16).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 4 = ["מצינו", "שם", "קטן", "משם"]) ∧
    (liableSmallName true true = true ∧ liableSmallName w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 18).take 6 = ["זאת", "אומרת", "סתום", "ועשאו", "פתוח", "כשר"]) ∧
    (validScroll true true = true ∧ validScroll false h = true ∧ validScroll true false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ShemFromShimonAndTheOpenedMem
