import VerifiedTalmud.Catalog
import VerifiedTalmud.RoofGapParadox
/-! 17a:4–5, 17a:10–11. The bent-wall explanation of Rav and Shmuel is tested against two proposed limitations. Original walls and intrinsically usable material can each be varied independently. For Rabba’s four cubits assume six handbreadths per cubit. Keep the air limit at three handbreadths. Contrast the earlier four-handbreadth problem using the same arbitrary units per handbreadth. -/
namespace Talmud.SkewersAcrossAShortGap
open Catalog

def paragraph4 : List String := ["גמ׳", "כל", "הני", "למה", "לי", "צריכא", "דאי", "אשמעינן", "בית", "שנפחת", "משום", "דהני", "מחיצות", "לבית", "עבידן", "אבל", "חצר", "המוקפת", "אכסדרה", "דמחיצות", "לאו", "לאכסדרה", "עבידי", "אימא", "לא", "צריכא"]
def paragraph5 : List String := ["ואי", "אשמעינן", "הני", "תרתי", "משום", "דסככן", "סכך", "כשר", "הוא", "אבל", "סוכה", "גדולה", "שהקיפוה", "בדבר", "שאין", "מסככין", "בו", "דסככה", "סכך", "פסול", "הוא", "אימא", "לא", "צריכא"]
def paragraph10 : List String := ["ואמרו", "לי", "אי", "הכי", "לדידך", "נמי", "דאמרת", "סכך", "פסול", "פוסל", "בארבע", "אמות", "מה", "אילו", "איכא", "סכך", "פסול", "פחות", "מד'", "אמות", "ואויר", "פחות", "משלשה", "מאי", "כשרה", "מלייה", "בשפודין", "מאי", "פסולה", "לא", "יהא", "אויר", "הפוסל", "בשלשה", "כסכך", "פסול", "הפוסל", "בארבע", "אמות"]
def paragraph11 : List String := ["ואמינא", "להו", "אנא", "האי", "מאי", "בשלמא", "לדידי", "דאמינא", "ארבע", "אמות"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph10 ++ paragraph11
def context17ap6 : List String := ["אמר", "רבה", "אשכחתינהו", "לרבנן", "דבי", "רב", "דיתבי", "וקאמרי", "אויר", "פוסל", "בשלשה", "סכך", "פסול", "פוסל", "בארבעה"]
def context17ap8 : List String := ["ואמרו", "לי", "בר", "מינה", "דההיא", "דרב", "ושמואל", "אמרי", "תרוייהו", "משום", "דופן", "עקומה", "נגעו", "בה"]
def context17bp1 : List String := ["משום", "שיעורא", "ולאו", "שיעורא", "הוא", "האי", "לאו", "שיעורא", "הוא", "כיון", "דלא", "שוו", "שיעורייהו", "להדדי", "לא", "מצטרפי"]
def narrow (originalWalls soundMaterial : Bool) := originalWalls && soundMaterial
def reversal (bad gap u : Nat) := bad < 24*u ∧ gap < 3*u ∧ 24*u ≤ bad + gap
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context17ap6.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rav» then decide ((context17ap8.drop 5).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((context17ap8.drop 6).take 3 = ["ושמואל", "אמרי", "תרוייהו"]) else
  false

theorem threeExamples  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 4 = ["דמחיצות", "לאו", "לאכסדרה", "עבידי"] ∧
     (words.drop 43).take 4 = ["דסככה", "סכך", "פסול", "הוא"]) ∧
    (narrow true true = true ∧ narrow false true = false ∧ narrow true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem fourCubits (b u : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 65).take 5 = ["סכך", "פסול", "פחות", "מד'", "אמות"] ∧
     (words.drop 75).take 2 = ["מלייה", "בשפודין"] ∧
     (words.drop 94).take 5 = ["בשלמא", "לדידי", "דאמינא", "ארבע", "אמות"]) ∧
    (((context17bp1.drop 9).take 7 = ["כיון", "דלא", "שוו", "שיעורייהו", "להדדי", "לא", "מצטרפי"]) ∧ (((∃ g, reversal b g u) ↔ 21*u < b ∧ b < 24*u) ∧ ((∃ g, Talmud.RoofGapParadox.reversal «rabbah-b-nachmani» b g u) ↔ u < b ∧ b < 4*u))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  refine ⟨?_, Talmud.RoofGapParadox.existsGap b u⟩
  constructor
  · rintro ⟨g,h⟩; unfold reversal at h; omega
  · intro h; exact ⟨24*u-b, by unfold reversal; omega⟩

end Talmud.SkewersAcrossAShortGap
