import VerifiedTalmud.Catalog
/-! 54b:6–7. The mishna lists eight: pit, Sinai, double payment, lost property, unloading, muzzling, diverse kinds and Shabbat. Yes; the same eight apply to them, the verse naming the ox or donkey as the usual case. -/
namespace Talmud.OxOrDonkeySpokenAsTheUsual
open Catalog

def paragraph6 : List String := ["מתני׳", "אחד", "שור", "ואחד", "כל", "בהמה", "לנפילת", "הבור", "ולהפרשת", "הר", "סיני", "ולתשלומי", "כפל", "ולהשבת", "אבידה", "לפריקה", "לחסימה", "לכלאים", "ולשבת"]
def paragraph7 : List String := ["וכן", "חיה", "ועוף", "כיוצא", "בהן", "א\"כ", "למה", "נאמר", "שור", "או", "חמור", "אלא", "שדבר", "הכתוב", "בהווה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev rules (domestic wild : Nat) : Nat := domestic + wild

theorem textualCase  :
    ((words.drop 6).take 13 = ["לנפילת", "הבור", "ולהפרשת", "הר", "סיני", "ולתשלומי", "כפל", "ולהשבת", "אבידה", "לפריקה", "לחסימה", "לכלאים", "ולשבת"]) ∧
    (rules 8 0 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["וכן", "חיה", "ועוף", "כיוצא", "בהן"]) ∧
    (rules 8 0 = rules 0 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxOrDonkeySpokenAsTheUsual
