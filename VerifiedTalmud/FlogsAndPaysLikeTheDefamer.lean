import VerifiedTalmud.Catalog
/-! 4b:1–2. The first flag marks Rabbi Meir’s view and the second the defamer, whom the Torah both flogs and fines. Rabbi Meir learns from the defamer that conspiring witnesses are flogged and pay, holding with Rabbi Akiva that their payment is a fine. -/
namespace Talmud.FlogsAndPaysLikeTheDefamer
open Catalog

def paragraph1 : List String := ["בשלמא", "לרבנן", "(דברים", "כה,", "ב)", "כדי", "רשעתו", "כתיב", "משום", "רשעה", "אחת", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "שתי", "רשעיות", "אלא", "רבי", "מאיר", "מ\"ט"]
def paragraph2 : List String := ["אמר", "עולא", "גמר", "ממוציא", "שם", "רע", "מה", "מוציא", "שם", "רע", "לוקה", "ומשלם", "אף", "כל", "לוקה", "ומשלם", "מה", "למוציא", "שם", "רע", "שכן", "קנס", "סבר", "לה", "כר'", "עקיבא", "דאמר", "עדים", "זוממין", "קנסא", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev twoPenalties (meirView defamer : Bool) := meirView || defamer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 20).take 2 = ["רבי", "מאיר"]) else
  if p = «ulla» then decide ((words.drop 24).take 1 = ["עולא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 48).take 1 = ["עקיבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 11 = ["משום", "רשעה", "אחת", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "שתי", "רשעיות"]) ∧
    (twoPenalties false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 10 = ["מה", "מוציא", "שם", "רע", "לוקה", "ומשלם", "אף", "כל", "לוקה", "ומשלם"]) ∧
    (twoPenalties true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FlogsAndPaysLikeTheDefamer
