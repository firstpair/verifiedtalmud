import VerifiedTalmud.Catalog
/-! 63a:1–2. Lacking the opening of the doors is like lacking an action, so the offering is not yet fit and slaughter outside carries no liability. The flags mark a missing action and fitness inside by the principle “since” (hoil). Rav Ḥisda made liability depend on the principle “since” the goats are fit inside for another purpose; liability needs both no missing action and that fitness. -/
namespace Talmud.GoatsBeforeTheDoorsOpened
open Catalog

def paragraph1 : List String := ["שחטן", "בחוץ", "קודם", "שנפתחו", "דלתות", "ההיכל", "פטור", "מ\"ט", "מחוסר", "פתיחה", "כמחוסר", "מעשה", "דמי"]
def paragraph2 : List String := ["ומי", "אית", "ליה", "לרב", "חסדא", "הואיל"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableOutside (lackingAction fitInsideByHoil : Bool) : Bool := !lackingAction && fitInsideByHoil

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 16).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 5 = ["מחוסר", "פתיחה", "כמחוסר", "מעשה", "דמי"]) ∧
    (liableOutside true h = false ∧ liableOutside false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (l h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 6 = ["ומי", "אית", "ליה", "לרב", "חסדא", "הואיל"]) ∧
    (liableOutside l h = true ↔ l = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

end Talmud.GoatsBeforeTheDoorsOpened
