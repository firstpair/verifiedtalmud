import VerifiedTalmud.Catalog
/-! 33a:7–9. Let the doorway height be three equal parts t. This is the placement reported from Shmuel. Measure in handbreadths, with p the height of the mezuzah and h the height of the beam. Rabbi Yose’s comparison with tefillin is quoted from the baraita and not modeled. -/
namespace Talmud.MezuzahHeightOpinions
open Catalog

def paragraph7 : List String := ["א\"ר", "זירא", "אמר", "רב", "מתנא", "אמר", "שמואל", "מצוה", "להניחה", "בתחלת", "שליש", "העליון", "ורב", "הונא", "אמר", "מגביה", "מן", "הקרקע", "טפח", "ומרחיק", "מן", "הקורה", "טפח", "וכל", "הפתח", "כולו", "כשר", "למזוזה"]
def paragraph8 : List String := ["מיתיבי", "מגביה", "מן", "הקרקע", "טפח", "ומרחיק", "מן", "הקורה", "טפח", "וכל", "הפתח", "כולו", "כשר", "למזוזה", "דברי", "רבי", "יהודה", "רבי", "יוסי", "אומר", "וקשרתם", "וכתבתם", "מה", "קשירה", "בגובה", "אף", "כתיבה", "בגובה"]
def paragraph9 : List String := ["בשלמא", "לרב", "הונא", "הוא", "דאמר", "כר'", "יהודה", "אלא", "לשמואל", "דאמר", "כמאן", "לא", "כר'", "יהודה", "ולא", "כר'", "יוסי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def valid (p h : Nat) := 1 ≤ p ∧ p + 1 ≤ h

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «rav-matenah» then decide ((words.drop 4).take 1 = ["מתנא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «rav-huna» then decide ((words.drop 12).take 3 = ["ורב", "הונא", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 42).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 45).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (h t : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 5 = ["מצוה", "להניחה", "בתחלת", "שליש", "העליון"]) ∧
    (h = 3*t → h - t = 2*t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p h : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 13 = ["מגביה", "מן", "הקרקע", "טפח", "ומרחיק", "מן", "הקורה", "טפח", "וכל", "הפתח", "כולו", "כשר", "למזוזה"] ∧
     (words.drop 50).take 6 = ["מה", "קשירה", "בגובה", "אף", "כתיבה", "בגובה"]) ∧
    (valid p h → 2 ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold valid
  omega

end Talmud.MezuzahHeightOpinions
