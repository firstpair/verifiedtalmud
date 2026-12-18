import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LanguageProximity
open Catalog
set_option autoImplicit false

def dispersed (p : Person) (l t : Nat) := p=«rabbi-oshaya» ∧ (0<l ∧ l<t)

def attribution18 : List String := ["א\"ר", "אושעיא", "מאי", "דכתיב", "(שופטים", "ה,", "יא)", "צדקת", "פרזונו", "בישראל", "צדקה", "עשה", "הקב\"ה", "בישראל", "שפזרן", "לבין", "האומות", "והיינו", "דא\"ל", "ההוא", "מינא", "לר'", "חנינא", "אנן", "מעלינן", "מינייכו", "כתיב", "בכו", "(מלכים", "א", "יא,", "טז)", "כי", "ששת", "חדשים", "ישב", "שם", "וגו'", "ואלו", "אנן", "איתינכו", "גבן", "כמה", "שני", "ולא", "קא", "עבדינן", "לכו", "מידי", "אמר", "לו", "רצונך", "יטפל", "לך", "תלמיד", "א'"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution18.drop 21).take 2 = ["לר'", "חנינא"]) else
  false

theorem outside (l t n : Nat) (x : dispersed «rabbi-oshaya» l t) (h : n≤l) : (participant «rabbi-chanina-b-chama» = true) ∧
    (0<t-l ∧ t-l≤t-n ∧ n≠t) := by
  refine ⟨by decide, ?_⟩
  unfold dispersed at *
  grind

theorem twoRealms (l t : Nat) (x : dispersed «rabbi-oshaya» l t) : (participant «rabbi-chanina-b-chama» = true) ∧
    (dispersed «rabbi-oshaya» (t-l) t ∧ t-(t-l)=l ∧ 2≤t) := by
  refine ⟨by decide, ?_⟩
  unfold dispersed at *
  grind

end Talmud.LanguageProximity
