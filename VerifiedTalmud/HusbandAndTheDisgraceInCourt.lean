import VerifiedTalmud.Catalog
/-! 46a:10–12. The first flag chooses Rabbi Meir’s view, the second marks a vow that needs a sage to dissolve it. A man does not mind his wife being shamed in court, so he may say he would have had a sage dissolve it. Rabbi Elazar of the baraita is taken to be Rabbi Elazar ben Shammua. A man does not want his wife shamed in court, so his claim is believed only about a vow he could have annulled himself. -/
namespace Talmud.HusbandAndTheDisgraceInCourt
open Catalog

def paragraph10 : List String := ["רבי", "מאיר", "אומר", "כל", "נדר", "שצריך", "וכו':", "תניא", "רבי", "אלעזר", "אומר", "לא", "אסרו", "צריך", "אלא", "מפני", "שאינו", "צריך"]
def paragraph11 : List String := ["במאי", "קמיפלגי", "ר\"מ", "סבר", "אדם", "רוצה", "שתתבזה", "אשתו", "בב\"ד"]
def paragraph12 : List String := ["ור\"א", "סבר", "אין", "אדם", "רוצה", "שתתבזה", "אשתו", "בב\"ד:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev claimCredible (meirView vowNeedsSage : Bool) := if meirView then vowNeedsSage else !vowNeedsSage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 4 = ["רבי", "מאיר", "אומר", "כל"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 8).take 4 = ["רבי", "אלעזר", "אומר", "לא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 22).take 4 = ["אדם", "רוצה", "שתתבזה", "אשתו"]) ∧
    (claimCredible true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 29).take 4 = ["אין", "אדם", "רוצה", "שתתבזה"]) ∧
    (claimCredible false v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.HusbandAndTheDisgraceInCourt
