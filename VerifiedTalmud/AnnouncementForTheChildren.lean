import VerifiedTalmud.Catalog
/-! 64a:1–3. Otherwise the institution of eiruv is forgotten in that alley; the flags mark that an eiruv is needed in law and that one is made. The adults hear it, but the children will later think an eiruv works even in a gentile’s place; the flags mark an eiruv made, an announcement and the children. Rava and Rav Huna son of Rav Yehoshua, named in the English, are not written in this Hebrew. -/
namespace Talmud.AnnouncementForTheChildren
open Catalog

def paragraph1 : List String := ["אם", "כן", "ביטלת", "תורת", "עירוב", "מאותו", "מבוי"]
def paragraph2 : List String := ["דמערבי", "יאמרו", "עירוב", "מועיל", "במקום", "נכרי", "דמכרזינן"]
def paragraph3 : List String := ["אכרזתא", "לדרדקי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev misleads (eiruvMade announced children : Bool) : Bool := eiruvMade && (!announced || children)
abbrev eiruvAbolished (needed : Bool) (made : Bool) : Bool := !needed && !made

theorem textualCase (m : Bool) :
    ((words.drop 0).take 7 = ["אם", "כן", "ביטלת", "תורת", "עירוב", "מאותו", "מבוי"]) ∧
    (eiruvAbolished true m = false ∧ eiruvAbolished false false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a c : Bool) :
    ((words.drop 14).take 2 = ["אכרזתא", "לדרדקי"]) ∧
    (misleads true true true = true ∧ misleads true true false = false ∧ misleads false a c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.AnnouncementForTheChildren
