import VerifiedTalmud.Catalog
/-! 27a:11–13. Count in units of value: he acquires up to what he paid, and all of it once the full price is paid. Taking possession of one of ten fields sold together, even in ten provinces, acquires all ten. -/
namespace Talmud.MoneyDeedAndPossession
open Catalog

def paragraph11 : List String := ["אמר", "רבא", "לא", "שנו", "אלא", "שנתן", "דמי", "כולן", "אבל", "לא", "נתן", "דמי", "כולן", "לא", "קנה", "אלא", "כנגד", "מעותיו"]
def paragraph12 : List String := ["תניא", "כוותיה", "דרבא", "יפה", "כח", "הכסף", "מכח", "השטר", "וכח", "השטר", "מכח", "הכסף", "יפה", "כח", "הכסף", "שהכסף", "פודין", "בו", "הקדשות", "ומעשר", "שני", "מה", "שאין", "כן", "בשטר", "ויפה", "כח", "השטר", "שהשטר", "מוציא", "בבת", "ישראל", "מה", "שאין", "כן", "בכסף"]
def paragraph13 : List String := ["ויפה", "כח", "שניהם", "מכח", "חזקה", "וכח", "חזקה", "מכח", "שניהם", "יפה", "כח", "שניהם", "ששניהם", "קונים", "בעבד", "עברי", "מה", "שאין", "כן", "בחזקה", "יפה", "כח", "חזקה", "שחזקה", "מכר", "לו", "עשר", "שדות", "בעשר", "מדינות", "כיון", "שהחזיק", "באחת", "מהם", "קנאם", "כולם"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev acquiredValue (paid total : Nat) : Nat := min paid total
abbrev acquiresAll (fields possessed : Nat) : Prop := 1 ≤ possessed ∧ possessed ≤ fields

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (p t : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 10 = ["אבל", "לא", "נתן", "דמי", "כולן", "לא", "קנה", "אלא", "כנגד", "מעותיו"]) ∧
    (p ≤ t → acquiredValue p t = p ∧ acquiredValue t t = t) := by
  refine ⟨by decide, ?_⟩
  unfold acquiredValue
  omega

theorem consequence (k : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 78).take 12 = ["מכר", "לו", "עשר", "שדות", "בעשר", "מדינות", "כיון", "שהחזיק", "באחת", "מהם", "קנאם", "כולם"]) ∧
    (1 ≤ k → k ≤ 10 → acquiresAll 10 k) := by
  refine ⟨by decide, ?_⟩
  unfold acquiresAll
  omega

end Talmud.MoneyDeedAndPossession
