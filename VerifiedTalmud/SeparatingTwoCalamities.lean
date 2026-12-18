import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 116a:3. Rabban Shimon ben Gamliel describes a separator between the two events. A strict intervening position in the sequence requires at least two steps. Given adjacent slots around the separator, any move away from that slot loses its separating function. The departure is read by Rabbi Ḥama, while Rav Ashi locates the passage among the standards. -/
namespace Talmud.SeparatingTwoCalamities
open Catalog

def words : List String := ["מאן", "תנא", "דפליג", "עליה", "דר'", "רשב\"ג", "הוא", "דתניא", "רשב\"ג", "אומר", "עתידה", "פרשה", "זו", "שתיעקר", "מכאן", "ותכתב", "במקומה", "ולמה", "כתבה", "כאן", "כדי", "להפסיק", "בין", "פורענות", "ראשונה", "לפורענות", "שנייה", "פורענות", "שנייה", "מאי", "היא", "(במדבר", "יא,", "א)", "ויהי", "העם", "כמתאוננים", "פורענות", "ראשונה", "(במדבר", "י,", "לג)", "ויסעו", "מהר", "ה'", "וא\"ר", "חמא", "בר'", "חנינא", "שסרו", "מאחרי", "ה'", "והיכן", "מקומה", "אמר", "רב", "אשי", "בדגלים"]

def betweenEvents (first passage second : Nat) := first < passage ∧ passage < second

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 2 = ["רשב\"ג", "אומר"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 46).take 3 = ["חמא", "בר'", "חנינא"]) else
  if p = «rav-ashi» then decide ((words.drop 55).take 2 = ["רב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 2 = ["עליה", "דר'"]) else
  false

theorem textualCase (f p s : Nat) :
    (participant «rabi» = true) ∧
    ((inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 7 = ["כדי", "להפסיק", "בין", "פורענות", "ראשונה", "לפורענות", "שנייה"]) ∧
    (betweenEvents f p s → f + 2 ≤ s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold betweenEvents
  omega

theorem consequence (f p s q : Nat) :
    (participant «rabi» = true) ∧
    ((inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 42).take 3 = ["ויסעו", "מהר", "ה'"] ∧
     (words.drop 49).take 3 = ["שסרו", "מאחרי", "ה'"] ∧
     (words.drop 52).take 6 = ["והיכן", "מקומה", "אמר", "רב", "אשי", "בדגלים"]) ∧
    (s = f + 2 → betweenEvents f p s → (betweenEvents f q s ↔ p = q))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold betweenEvents
  omega

end Talmud.SeparatingTwoCalamities
