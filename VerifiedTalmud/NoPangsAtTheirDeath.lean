import VerifiedTalmud.Catalog
/-! 31b:5. Ḥared (anxious) and atzuv (sad), two words. Rava bar Rav Ulla is the catalog’s rava-bar-ulla (Hebrew רבא בר עולא). Rabbah expounds “this is their way, their folly”, in line with Rava bar Rav Ulla. -/
namespace Talmud.NoPangsAtTheirDeath
open Catalog

def words : List String := ["דרש", "רבא", "בר", "רב", "עולא", "מאי", "דכתיב", "(תהלים", "עג,", "ד)", "כי", "אין", "חרצובות", "למותם", "ובריא", "אולם", "אמר", "הקב\"ה", "לא", "דיין", "לרשעים", "שאינן", "חרדין", "ועצבין", "מיום", "המיתה", "אלא", "שלבם", "בריא", "להן", "כאולם", "והיינו", "דאמר", "רבה", "מאי", "דכתיב", "(תהלים", "מט,", "יד)", "זה", "דרכם", "כסל", "למו", "יודעין", "רשעים", "שדרכם", "למיתה", "ויש", "להם", "חלב", "על", "כסלם", "שמא", "תאמר", "שכחה", "היא", "מהן", "ת\"ל", "ואחריהם", "בפיהם", "ירצו", "סלה:"]

abbrev acronym (hared atzuv : Bool) : Nat := (if hared then 1 else 0) + (if atzuv then 1 else 0)
abbrev expounder (p : Person) : Bool := decide (p = «rava-bar-ulla») || decide (p = «rabbah-b-nachmani»)

def inPassage (p : Person) : Bool :=
  if p = «rava-bar-ulla» then decide ((words.drop 1).take 4 = ["רבא", "בר", "רב", "עולא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 33).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rava-bar-ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 4 = ["כי", "אין", "חרצובות", "למותם"]) ∧
    (acronym true true = 2 ∧ acronym true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava-bar-ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 31).take 3 = ["והיינו", "דאמר", "רבה"]) ∧
    (expounder «rava-bar-ulla» = true ∧ expounder «rabbah-b-nachmani» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoPangsAtTheirDeath
