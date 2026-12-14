import VerifiedTalmud.Catalog
/-! 82a:5–8. Let t be the time of taking and s the time of slaughter on one scale, with taking first. The flags record whether taking forbids the birds and whether a stage before the killing forbids the heifer. The analogy makes the two agree. -/
namespace Talmud.HeiferAndBirdsTiming
open Catalog

def paragraph5 : List String := ["א\"ר", "פנחס", "בריה", "דרב", "אמי", "אנן", "משמיה", "דרשב\"ל", "מתנינן", "לה", "עגלה", "ערופה", "אינה", "משנה", "א\"ר", "אשי", "כי", "הוינן", "בי", "רב", "פפי", "קשיא", "לן", "מי", "אמר", "רשב\"ל", "הכי"]
def paragraph6 : List String := ["והא", "איתמר", "צפורי", "מצורע", "מאימתי", "נאסרין", "רבי", "יוחנן", "אמר", "משעת", "שחיטה", "ורשב\"ל", "אמר", "משעת", "לקיחה", "ואמרינן", "מ\"ט", "דרבי", "שמעון", "בן", "לקיש"]
def paragraph7 : List String := ["גמר", "קיחה", "קיחה", "מעגלה", "ערופה"]
def paragraph8 : List String := ["אלא", "אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "עגלה", "ערופה", "אינה", "משנה:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev borrowed (birds heifer : Bool) := birds == heifer

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 20).take 1 = ["פפי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 4 = ["רבי", "יוחנן", "אמר", "משעת"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 45).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 56).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 1 = ["אשי"]) else
  false

theorem textualCase (t s : Nat) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 5 = ["רבי", "יוחנן", "אמר", "משעת", "שחיטה"] ∧
     (words.drop 39).take 3 = ["אמר", "משעת", "לקיחה"]) ∧
    (t < s → t ≠ s ∧ t ≤ s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b h : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 48).take 5 = ["גמר", "קיחה", "קיחה", "מעגלה", "ערופה"]) ∧
    (borrowed b h = true ↔ b = h) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

end Talmud.HeiferAndBirdsTiming
