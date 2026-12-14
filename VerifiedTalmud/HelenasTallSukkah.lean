import VerifiedTalmud.Catalog
/-! 2b:14–15. The number is the height in cubits. The Sages allow up to twenty, Rabbi Yehuda up to forty or fifty, taken as fifty. Her sukka was higher than twenty cubits; if within fifty it is fit on Rabbi Yehuda’s view and not on the Sages’, which is why he cites it. -/
namespace Talmud.HelenasTallSukkah
open Catalog

def paragraph14 : List String := ["מיתיבי", "סוכה", "שהיא", "גבוהה", "למעלה", "מעשרים", "אמה", "פסולה", "ורבי", "יהודה", "מכשיר", "עד", "ארבעים", "וחמשים", "אמה"]
def paragraph15 : List String := ["אמר", "רבי", "יהודה", "מעשה", "בהילני", "המלכה", "בלוד", "שהיתה", "סוכתה", "גבוהה", "מעשרים", "אמה", "והיו", "זקנים", "נכנסין", "ויוצאין", "לשם", "ולא", "אמרו", "לה", "דבר", "אמרו", "לו", "משם", "ראייה", "אשה", "היתה", "ופטורה", "מן", "הסוכה", "אמר", "להן", "והלא", "שבעה", "בנים", "הוו", "לה", "ועוד", "כל", "מעשיה", "לא", "עשתה", "אלא", "על", "פי", "חכמים"]

def words : List String := paragraph14 ++ paragraph15
abbrev fitForSages (h : Nat) : Prop := h ≤ 20
abbrev fitForYehuda (h : Nat) : Prop := h ≤ 50

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["ורבי", "יהודה", "מכשיר"]) else
  if p = «queen-helena» then decide ((words.drop 19).take 2 = ["בהילני", "המלכה"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «queen-helena» = true ∧
     (words.drop 1).take 14 = ["סוכה", "שהיא", "גבוהה", "למעלה", "מעשרים", "אמה", "פסולה", "ורבי", "יהודה", "מכשיר", "עד", "ארבעים", "וחמשים", "אמה"]) ∧
    (fitForSages h → fitForYehuda h) := by
  refine ⟨by decide, ?_⟩
  unfold fitForSages fitForYehuda
  omega

theorem consequence (h : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «queen-helena» = true ∧
     (words.drop 22).take 5 = ["שהיתה", "סוכתה", "גבוהה", "מעשרים", "אמה"]) ∧
    (20 < h ∧ h ≤ 50 → fitForYehuda h ∧ ¬ fitForSages h) := by
  refine ⟨by decide, ?_⟩
  unfold fitForSages fitForYehuda
  omega

end Talmud.HelenasTallSukkah
