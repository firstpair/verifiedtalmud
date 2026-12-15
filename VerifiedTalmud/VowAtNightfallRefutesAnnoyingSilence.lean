import VerifiedTalmud.Catalog
/-! 79a:7. The flags mark that it is still before nightfall and that his silence was meant to annoy her. The mishna lets him annul only before dark. The flags are as before. The view that annoying silence still allows annulment (which the English ascribes to Rabbi Ḥanina, not named in this paragraph) disagrees with the mishna after nightfall exactly when the silence counts as annoying. -/
namespace Talmud.VowAtNightfallRefutesAnnoyingSilence
open Catalog

def words : List String := ["מתיב", "רבא", "נדרה", "עם", "חשכה", "מפר", "לה", "עד", "שלא", "חשכה", "שאם", "לא", "הפר", "וחשכה", "אינו", "יכול", "להפר", "אמאי", "להוי", "כשותק", "על", "מנת", "למיקט", "תיובתא"]

abbrev mayAnnulHanina (beforeNightfall silentToAnnoy : Bool) : Bool := beforeNightfall || silentToAnnoy
abbrev mishnaAllows (beforeNightfall silentToAnnoy : Bool) : Bool := beforeNightfall

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["נדרה", "עם", "חשכה", "מפר", "לה", "עד", "שלא", "חשכה"]) ∧
    (mishnaAllows b s = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 6 = ["אמאי", "להוי", "כשותק", "על", "מנת", "למיקט"]) ∧
    ((mayAnnulHanina false s = mishnaAllows false s) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VowAtNightfallRefutesAnnoyingSilence
