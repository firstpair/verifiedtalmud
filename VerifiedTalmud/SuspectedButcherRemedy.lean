import VerifiedTalmud.Catalog
/-! 25a:10–12. The second flag marks the possibility that the butcher was only pretending. He must go where he is unknown and there return a valuable lost item or discard valuable forbidden meat of his own. Rav Idi bar Avin, whose rule this is, is left unnamed because two sages bear the name. -/
namespace Talmud.SuspectedButcherRemedy
open Catalog

def paragraph10 : List String := ["ההוא", "טבחא", "דאישתכח", "דנפקא", "טריפתא", "מתותי", "ידיה", "פסליה", "רב", "נחמן", "ועבריה", "אזל", "רבי", "מזיה", "וטופריה", "סבר", "רב", "נחמן", "לאכשוריה"]
def paragraph11 : List String := ["א\"ל", "רבא", "דילמא", "איערומי", "קא", "מערים"]
def paragraph12 : List String := ["אלא", "מאי", "תקנתיה", "כדרב", "אידי", "בר", "אבין", "דאמר", "רב", "אידי", "בר", "אבין", "החשוד", "על", "הטריפות", "אין", "לו", "תקנה", "עד", "שילך", "למקום", "שאין", "מכירין", "אותו", "ויחזיר", "אבידה", "בדבר", "חשוב", "או", "שיוציא", "טריפה", "מתחת", "ידו", "בדבר", "חשוב", "משלו:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev trusted (grewHairAndNails mayBeRuse : Bool) := grewHairAndNails && !mayBeRuse
abbrev restored (unknownPlace costlyHonesty : Bool) := unknownPlace && costlyHonesty

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 3 = ["רב", "נחמן", "ועבריה"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 4 = ["דילמא", "איערומי", "קא", "מערים"]) ∧
    (trusted true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (u c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 6 = ["עד", "שילך", "למקום", "שאין", "מכירין", "אותו"]) ∧
    (restored u c = true ↔ u = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases c <;> decide

end Talmud.SuspectedButcherRemedy
