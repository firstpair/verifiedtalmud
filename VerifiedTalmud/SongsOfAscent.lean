import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Sukkah 53a:12–53b:2. SOURCE: the revised narrative has
a descent followed by a rise. MODEL: depth increases downward.
The individual changes are unknown. Equal effects are an extra
hypothesis. Ulla's inference is kept within the narrative. -/
namespace Talmud.SongsOfAscent
open Catalog

def fall : List String := ["שיתסר", "אלפי", "גרמידי"]
def rise : List String := ["חמש", "עשרה", "מעלות", "ואסקיה", "חמיסר", "אלפי", "גרמידי", "ואוקמיה", "באלפי", "גרמידי"]

def story (king interpreter : Person) (down up finalDepth : Nat) :=
  king=«king-david» ∧ interpreter=«ulla» ∧ down=16000 ∧ up=15000 ∧ finalDepth+up=down

def following : List String := ["כתב", "שם", "אחספא", "ושדי", "לתהומא", "ונחית", "תהומא", "שיתסר", "אלפי", "גרמידי", "כי", "חזי", "דנחית", "טובא", "אמר", "כמה", "דמידלי", "טפי", "מירטב", "עלמא", "אמר", "חמש", "עשרה", "מעלות", "ואסקיה", "חמיסר", "אלפי", "גרמידי", "ואוקמיה", "באלפי", "גרמידי", "אמר", "עולא", "ש\"מ", "סומכא", "דארעא", "אלפי", "גרמידי", "והא", "חזינן", "דכרינן", "פורתא", "ונפקי", "מיא", "אמר", "רב", "משרשיא", "ההוא", "מסולמא", "דפרת:"]
def attribution12 : List String := ["חמש", "עשרה", "מעלות:", "אמר", "ליה", "רב", "חסדא", "לההוא", "מדרבנן", "דהוי", "קמסדר", "אגדתא", "קמיה", "א\"ל", "שמיע", "לך", "הני", "חמש", "עשרה", "מעלות", "כנגד", "מי", "אמרם", "דוד", "א\"ל", "הכי", "אמר", "רבי", "יוחנן", "בשעה", "שכרה", "דוד", "שיתין", "קפא", "תהומא", "ובעי", "למשטפא", "עלמא", "אמר", "דוד", "חמש", "עשרה", "מעלות", "והורידן", "אי", "הכי", "חמש", "עשרה", "מעלות", "יורדות", "מיבעי", "ליה"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution12.drop 5).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 27).take 2 = ["רבי", "יוחנן"]) else
  if p = «ulla» then decide ((following.drop 31).take 2 = ["אמר","עולא"]) else
  false

theorem endPoint (d u f : Nat) (h : story «king-david» «ulla» d u f) :
    f=1000 ∧ f<d := by
  simp [story] at h
  omega

theorem direction (d u f : Nat) (h : story «king-david» «ulla» d u f) :
    (participant «rav-chisda» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «ulla» = true) ∧
    (d+u ≠ f) := by
  refine ⟨by decide, ?_⟩
  simp [story] at h
  omega

theorem equalParts (k f : Nat) :
    story «king-david» «ulla» 16000 (15*k) f ↔ k=1000 ∧ f=1000 := by
  simp [story]
  omega

theorem nonuniform : ∃ changes : List Nat, changes.length=15 ∧
    story «king-david» «ulla» 16000 changes.sum 1000 ∧ 999 ∈ changes ∧ 1001 ∈ changes := by
  refine ⟨999 :: 1001 :: List.replicate 13 1000,?_⟩
  simp [story]

theorem threshold (d u f n : Nat) (h : story «king-david» «ulla» d u f) (hn : n≤15) :
    d-1000*n ≤ f ↔ n=15 := by
  simp [story] at h
  omega

def explanation (p : Person) (localWater : Bool) (observed depth : Nat) :=
  p=«rav-mesharshiya» ∧ (localWater=false → observed=depth)

theorem shallow (n f : Nat) (h : story «king-david» «ulla» 16000 15000 f) (lt : n<1000) (b : Bool) :
    explanation «rav-mesharshiya» b n f ↔ b=true := by
  have u := (endPoint _ _ _ h).1
  cases b <;> simp [explanation] <;> omega

end Talmud.SongsOfAscent
