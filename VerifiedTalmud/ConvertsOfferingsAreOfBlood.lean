import VerifiedTalmud.Catalog
/-! 9a:2–3. The first flag says it is an offering of blood, the second that it is a meal offering. As Israel entered with blood offerings, so converts; a meal offering does not count. The first flag says the convert is likened to Israel’s persons, the second that he is likened to their offerings. The verse likens him to “you”, not to your offerings, so he need not bring both. -/
namespace Talmud.ConvertsOfferingsAreOfBlood
open Catalog

def paragraph2 : List String := ["תניא", "אידך", "(במדבר", "טו,", "יד)", "יעשה", "אשה", "ריח", "ניחוח", "לה'", "שומע", "אני", "כל", "שעולה", "לאשים", "אפילו", "מנחה", "ת\"ל", "(במדבר", "טו,", "יד)", "כאשר", "תעשו", "כן", "יעשה", "מה", "אתם", "מיני", "דמים", "אף", "הם", "מיני", "דמים"]
def paragraph3 : List String := ["אי", "מה", "אתם", "עולה", "ושלמים", "אף", "הם", "עולה", "ושלמים", "ת\"ל", "(במדבר", "טו,", "טו)", "ככם", "כגר", "יהיה", "לכם", "הקשתיו", "ולא", "(לדבר", "אחר)", "לקרבנותיכם"]

def words : List String := paragraph2 ++ paragraph3
abbrev fitForEntry (bloodOffering mealOffering : Bool) : Bool := bloodOffering && !mealOffering
abbrev mustBringBoth (likenedPerson likenedOfferings : Bool) : Bool := likenedPerson && likenedOfferings

theorem textualCase (b : Bool) :
    ((words.drop 25).take 8 = ["מה", "אתם", "מיני", "דמים", "אף", "הם", "מיני", "דמים"]) ∧
    (fitForEntry b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    ((words.drop 46).take 5 = ["ככם", "כגר", "יהיה", "לכם", "הקשתיו"]) ∧
    (mustBringBoth p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ConvertsOfferingsAreOfBlood
