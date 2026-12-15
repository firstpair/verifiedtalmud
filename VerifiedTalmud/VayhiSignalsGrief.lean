import VerifiedTalmud.Catalog
/-! 10b:4–5. Rabbi Levi, or Rabbi Yonatan (the Amora), reports a tradition from the Men of the Great Assembly; flags: the verse says vayhi, it is one of the exceptions the Gemara raises later. There was Haman; likewise “vayhi in the days the judges ruled” was followed by famine. -/
namespace Talmud.VayhiSignalsGrief
open Catalog

def paragraph4 : List String := ["ויהי", "בימי", "אחשורוש", "אמר", "רבי", "לוי", "ואיתימא", "רבי", "יונתן", "דבר", "זה", "מסורת", "בידינו", "מאנשי", "כנסת", "הגדולה", "כל", "מקום", "שנאמר", "ויהי", "אינו", "אלא", "לשון", "צער"]
def paragraph5 : List String := ["ויהי", "בימי", "אחשורוש", "(אסתר", "א,", "א)", "הוה", "המן", "ויהי", "בימי", "שפוט", "השופטים", "(רות", "א,", "א)", "הוה", "רעב", "ויהי", "כי", "החל", "האדם", "לרוב", "(בראשית", "ו,", "א)", "וירא", "ה'", "כי", "רבה", "רעת", "האדם", "(בראשית", "ו,", "ה)"]

def words : List String := paragraph4 ++ paragraph5
abbrev signalsGrief (vayhi exception : Bool) : Bool := vayhi && !exception

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 4).take 2 = ["רבי", "לוי"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 7).take 2 = ["רבי", "יונתן"]) else
  if p = «ahasuerus» then decide ((words.drop 2).take 1 = ["אחשורוש"]) else
  if p = «haman» then decide ((words.drop 31).take 1 = ["המן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «haman» = true ∧
     (words.drop 16).take 8 = ["כל", "מקום", "שנאמר", "ויהי", "אינו", "אלא", "לשון", "צער"]) ∧
    (signalsGrief true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «haman» = true ∧
     (words.drop 30).take 2 = ["הוה", "המן"]) ∧
    (signalsGrief true false = true ∧ signalsGrief false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VayhiSignalsGrief
