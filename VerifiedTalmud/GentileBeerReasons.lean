import VerifiedTalmud.Catalog
/-! 31b:3–4. The flag marks the season of the winepresses, when everyone is about. The first two flags record a concern for marriage and a concern for exposed liquid. The third selects the reason reported by Rami bar Ḥama. -/
namespace Talmud.GentileBeerReasons
open Catalog

def paragraph3 : List String := ["מתקיף", "לה", "רבי", "ירמיה", "מידי", "הנך", "דעיר", "לא", "בדרך", "אתו", "אלא", "אמר", "רבי", "ירמיה", "בין", "הגיתות", "שנינו", "כיון", "דכולי", "עלמא", "אפכי", "מירתת", "אמר", "השתא", "אי", "חזי", "לי", "מפסדו", "לי"]
def paragraph4 : List String := ["אתמר", "מפני", "מה", "אסרו", "שכר", "של", "עובדי", "כוכבים", "רמי", "בר", "חמא", "אמר", "רבי", "יצחק", "משום", "חתנות", "רב", "נחמן", "אמר", "משום", "גילוי"]

def words : List String := paragraph3 ++ paragraph4
abbrev afraid (pressSeason : Bool) := pressSeason
abbrev forbidden (marriage exposure firstView : Bool) := if firstView then marriage else exposure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 1 = ["ירמיה"]) else
  if p = «rami-b-hama» then decide ((words.drop 37).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 42).take 1 = ["יצחק"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 46).take 1 = ["נחמן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 14).take 3 = ["בין", "הגיתות", "שנינו"]) ∧
    (afraid p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m e : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 43).take 2 = ["משום", "חתנות"] ∧
     (words.drop 48).take 2 = ["משום", "גילוי"]) ∧
    (forbidden m e true ≠ forbidden m e false ↔ m ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.GentileBeerReasons
