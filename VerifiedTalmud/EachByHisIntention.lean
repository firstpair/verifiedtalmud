import VerifiedTalmud.Catalog
/-! 102b:7–10. The flag marks an intention to eat it limb by limb. Rava answers Abaye that each is judged by his own intention. The flags mark an intention to eat it dead and actually eating it alive. -/
namespace Talmud.EachByHisIntention
open Catalog

def paragraph7 : List String := ["אמר", "רבא", "את\"ל", "סבר", "רבי", "מחשבת", "אוכלין", "שמה", "מחשבה", "חישב", "לאוכלה", "אבר", "אבר", "ואכלה", "כולה", "חייב"]
def paragraph8 : List String := ["א\"ל", "אביי", "ומי", "איכא", "מידי", "דאילו", "אכיל", "ליה", "אחר", "לא", "מיחייב", "ואכיל", "ליה", "האי", "מיחייב", "אמר", "ליה", "זה", "לפי", "מחשבתו", "וזה", "לפי", "מחשבתו"]
def paragraph9 : List String := ["ואמר", "רבא", "אם", "תמצא", "לומר", "סבר", "ר'", "אלעזר", "בר", "ר'", "שמעון", "מחשבת", "אוכלין", "שמה", "מחשבה", "חישב", "לאוכלה", "מתה", "ואכלה", "חיה", "פטור"]
def paragraph10 : List String := ["א\"ל", "אביי", "ומי", "איכא", "מידי", "דאילו", "אכיל", "ליה", "אחר", "מחייב", "ואכיל", "ליה", "האי", "פטור", "א\"ל", "זה", "לפי", "מחשבתו", "וזה", "לפי", "מחשבתו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev liableByIntent (limbByLimb : Bool) := limbByLimb
abbrev exempt (intendedDead ateAlive : Bool) := intendedDead && ateAlive

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  if p = «rabi» then decide ((words.drop 3).take 2 = ["סבר", "רבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 46).take 4 = ["אלעזר", "בר", "ר'", "שמעון"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 9).take 7 = ["חישב", "לאוכלה", "אבר", "אבר", "ואכלה", "כולה", "חייב"] ∧
     (words.drop 33).take 6 = ["זה", "לפי", "מחשבתו", "וזה", "לפי", "מחשבתו"]) ∧
    (liableByIntent a ≠ liableByIntent b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 54).take 6 = ["חישב", "לאוכלה", "מתה", "ואכלה", "חיה", "פטור"]) ∧
    (exempt d a = true ↔ d = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.EachByHisIntention
