import VerifiedTalmud.Catalog
/-! 101b:10–14. Test the answer about a meal offering rendered piggul. Later dedication allows a prior interval. With dedication before harvest the only further route considered is redemption while pure before entering the vessel. The broader report permits redemption even while pure. Compare both reports at the same time of dedication. The objection concerns a possible opportunity, without asserting actual redemption. -/
namespace Talmud.OshayaAndTheWindowForRedemption
open Catalog

def paragraph10 : List String := ["(והא)", "ופיגול", "בין", "בקדשי", "קדשים", "בין", "בקדשים", "קלים", "אינו", "מטמא", "טומאת", "אוכלין", "פיגל", "במנחה", "מטמא", "טומאת", "אוכלין"]
def paragraph11 : List String := ["לא", "קשיא", "כאן", "שהיתה", "לה", "שעת", "הכושר", "כאן", "שלא", "היתה", "לה", "שעת", "הכושר"]
def paragraph12 : List String := ["היכי", "דמי", "דלא", "היתה", "לה", "שעת", "הכושר", "דאקדשינהו", "במחובר"]
def paragraph13 : List String := ["וליפרקינהו", "הניחא", "להך", "לישנא", "דאמר", "רבי", "אושעיא", "טמאין", "נפדין", "טהורין", "אין", "נפדין", "שפיר"]
def paragraph14 : List String := ["אלא", "להך", "לישנא", "דאמר", "אפילו", "טהורין", "נפדין", "לפרקינהו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev redeem1403 (broad impure : Bool) := broad || impure
abbrev window1403 (attached broad : Bool) := !attached || redeem1403 broad false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 44).take 2 = ["רבי", "אושעיא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 12).take 5 = ["פיגל", "במנחה", "מטמא", "טומאת", "אוכלין"] ∧
     (words.drop 19).take 11 = ["כאן", "שהיתה", "לה", "שעת", "הכושר", "כאן", "שלא", "היתה", "לה", "שעת", "הכושר"] ∧
     (words.drop 37).take 2 = ["דאקדשינהו", "במחובר"]) ∧
    (window1403 a b = false ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 46).take 6 = ["טמאין", "נפדין", "טהורין", "אין", "נפדין", "שפיר"] ∧
     (words.drop 56).take 4 = ["אפילו", "טהורין", "נפדין", "לפרקינהו"]) ∧
    (window1403 a true ≠ window1403 a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OshayaAndTheWindowForRedemption
