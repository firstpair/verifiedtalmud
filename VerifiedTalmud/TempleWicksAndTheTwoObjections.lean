import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21a:9–11. Model only the two necessary conditions in the teaching about the regular Temple lamp. The festival rejoicing changes the setting. The linen reading of Rabba bar Mattana changes the material. -/
namespace Talmud.TempleWicksAndTheTwoObjections
open Catalog

def paragraph9 : List String := ["תני", "רמי", "בר", "חמא", "פתילות", "ושמנים", "שאמרו", "חכמים", "אין", "מדליקין", "בהן", "בשבת", "אין", "מדליקין", "בהן", "במקדש", "משום", "שנא'", "(שמות", "כז,", "כ)", "להעלות", "נר", "תמיד", "הוא", "תני", "לה", "והוא", "אמר", "לה", "כדי", "שתהא", "שלהבת", "עולה", "מאיליה", "ולא", "שתהא", "עולה", "על", "ידי", "דבר", "אחר"]
def paragraph10 : List String := ["תנן", "מבלאי", "מכנסי", "כהנים", "ומהמיניהם", "היו", "מפקיעין", "ומהן", "מדליקין", "שמחת", "בית", "השואבה", "שאני"]
def paragraph11 : List String := ["ת\"ש", "דתני", "רבה", "בר", "מתנה", "בגדי", "כהונה", "שבלו", "מפקיעין", "אותן", "ומהן", "היו", "עושין", "פתילות", "למקדש", "מאי", "לאו", "דכלאים", "לא", "דבוץ:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev candidate (sabbathOK risesAlone : Bool) := sabbathOK && risesAlone
abbrev objection (regular mixed : Bool) := regular && mixed

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabba-bar-mattana-shabbat-21a» then decide ((words.drop 57).take 3 = ["רבה", "בר", "מתנה"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabba-bar-mattana-shabbat-21a» = true ∧
     (words.drop 8).take 8 = ["אין", "מדליקין", "בהן", "בשבת", "אין", "מדליקין", "בהן", "במקדש"] ∧
     (words.drop 30).take 5 = ["כדי", "שתהא", "שלהבת", "עולה", "מאיליה"]) ∧
    (candidate s r = false ↔ s = false ∨ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (m r : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabba-bar-mattana-shabbat-21a» = true ∧
     (words.drop 51).take 4 = ["שמחת", "בית", "השואבה", "שאני"] ∧
     (words.drop 70).take 5 = ["מאי", "לאו", "דכלאים", "לא", "דבוץ:"]) ∧
    (objection false m = false ∧ objection r false = false ∧ objection true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

end Talmud.TempleWicksAndTheTwoObjections
