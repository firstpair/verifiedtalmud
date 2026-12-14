import VerifiedTalmud.Catalog
/-! 39b:8–11. The flags record the broken piece and the whole loaf. Both are held together because the verse calls it bread of affliction. Rabbi Abba requires two loaves on Shabbat. Rav Ashi reports that Rav Kahana held two and broke one; Rav Kahana and Ravina are left unlinked because of namesakes. -/
namespace Talmud.BreakingBreadOnShabbat
open Catalog

def paragraph8 : List String := ["אמר", "רב", "פפא", "הכל", "מודים", "בפסח", "שמניח", "פרוסה", "בתוך", "שלמה", "ובוצע", "מאי", "טעמא", "(דברים", "טז,", "ג)", "לחם", "עוני", "כתיב"]
def paragraph9 : List String := ["א\"ר", "אבא", "ובשבת", "חייב", "אדם", "לבצוע", "על", "שתי", "ככרות", "מ\"ט", "(שמות", "טז,", "כב)", "לחם", "משנה", "כתיב"]
def paragraph10 : List String := ["א\"ר", "אשי", "חזינא", "ליה", "לרב", "כהנא", "דנקיט", "תרתי", "ובצע", "חדא", "ר'", "זירא", "הוה", "בצע", "אכולא", "שירותא", "א\"ל", "רבינא", "לרב", "אשי", "והא", "קא", "מתחזי", "כרעבתנותא", "אמר", "[ליה]", "כיון", "דכל", "יומא", "לא", "קעביד", "הכי", "והאידנא", "קא", "עביד", "לא", "מתחזי", "כרעבתנותא"]
def paragraph11 : List String := ["רב", "אמי", "ורב", "אסי", "כי", "הוה", "מתרמי", "להו", "ריפתא", "דערובא", "מברכין", "עליה", "המוציא", "לחם", "מן", "הארץ", "אמרי", "הואיל", "ואתעביד", "ביה", "מצוה", "חדא", "נעביד", "ביה", "מצוה", "אחריתי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev passoverBreak (piece whole : Bool) := piece && whole

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-abba» then decide ((words.drop 20).take 2 = ["אבא", "ובשבת"]) else
  if p = «rav-ashi» then decide ((words.drop 36).take 2 = ["אשי", "חזינא"]) else
  if p = «rav-zera» then decide ((words.drop 46).take 3 = ["זירא", "הוה", "בצע"]) else
  if p = «rabbi-ammi» then decide ((words.drop 73).take 2 = ["רב", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 75).take 2 = ["ורב", "אסי"]) else
  false

theorem textualCase (p w : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 6).take 5 = ["שמניח", "פרוסה", "בתוך", "שלמה", "ובוצע"]) ∧
    (passoverBreak p w = true ↔ p = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (h b : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 22).take 6 = ["חייב", "אדם", "לבצוע", "על", "שתי", "ככרות"] ∧
     (words.drop 41).take 4 = ["דנקיט", "תרתי", "ובצע", "חדא"]) ∧
    (h = 2 → b = 1 → b < h ∧ h - b = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BreakingBreadOnShabbat
