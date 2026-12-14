import VerifiedTalmud.Catalog
/-! 10a:1–2. Each flag records whether that clause follows Rabbi Shimon. Rav Geviha of Bei Katil reports this to Rav Ashi. Count the impure meat of most sacred offerings and the sacrificial portions of lesser offerings after they were brought up. -/
namespace Talmud.FirstClauseShimonLastRabbis
open Catalog

def paragraph1 : List String := ["וסיפא", "רבנן", "אמר", "רב", "גביהא", "דבי", "כתיל", "לרב", "אשי", "הכי", "אמר", "אביי", "רישא", "רבי", "שמעון", "וסיפא", "רבנן"]
def paragraph2 : List String := ["אמר", "רבא", "הכל", "מודים", "שאם", "נהנה", "מבשר", "קדשי", "קדשים", "שנטמא", "(קודם", "זריקה)", "ומאימורי", "קדשים", "קלין", "לאחר", "שהעלן", "דפטור"]

def words : List String := paragraph1 ++ paragraph2
abbrev splitAuthorship (firstIsShimon lastIsShimon : Bool) := firstIsShimon && !lastIsShimon

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["לרב", "אשי"]) else
  if p = «abaye» then decide ((words.drop 10).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 17).take 2 = ["אמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 2 = ["רבי", "שמעון"]) else
  if p = «rav-geviha-of-bei-katil» then decide ((words.drop 4).take 3 = ["גביהא", "דבי", "כתיל"]) else
  false

theorem textualCase (f l : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-geviha-of-bei-katil» = true ∧
     (words.drop 12).take 5 = ["רישא", "רבי", "שמעון", "וסיפא", "רבנן"]) ∧
    (splitAuthorship f l = true ↔ f = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-geviha-of-bei-katil» = true ∧
     (words.drop 23).take 4 = ["מבשר", "קדשי", "קדשים", "שנטמא"] ∧
     (words.drop 29).take 6 = ["ומאימורי", "קדשים", "קלין", "לאחר", "שהעלן", "דפטור"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FirstClauseShimonLastRabbis
