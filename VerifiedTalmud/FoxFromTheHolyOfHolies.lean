import VerifiedTalmud.Catalog
/-! 24b:2. The first flag marks the Holy of Holies, the second that foxes walk there. The Sages wept because foxes walk in the place where a non-priest who approaches dies; Rabbi Akiva asked why they wept. The first flag marks arrival at Mount Scopus, the second that the Temple lay in ruins. They rent their garments on reaching Mount Scopus. -/
namespace Talmud.FoxFromTheHolyOfHolies
open Catalog

def words : List String := ["שוב", "פעם", "אחת", "היו", "עולין", "לירושלים", "כיון", "שהגיעו", "להר", "הצופים", "קרעו", "בגדיהם", "כיון", "שהגיעו", "להר", "הבית", "ראו", "שועל", "שיצא", "מבית", "קדשי", "הקדשים", "התחילו", "הן", "בוכין", "ור\"ע", "מצחק", "אמרו", "לו", "מפני", "מה", "אתה", "מצחק", "אמר", "להם", "מפני", "מה", "אתם", "בוכים", "אמרו", "לו", "מקום", "שכתוב", "בו", "(במדבר", "א,", "נא)", "והזר", "הקרב", "יומת", "ועכשיו", "שועלים", "הלכו", "בו", "ולא", "נבכה"]

abbrev shouldWeep (holyOfHolies foxesWalk : Bool) : Bool := holyOfHolies && foxesWalk
abbrev rendGarments (reachedScopus templeRuined : Bool) : Bool := reachedScopus && templeRuined

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 25).take 2 = ["ור\"ע", "מצחק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 47).take 9 = ["והזר", "הקרב", "יומת", "ועכשיו", "שועלים", "הלכו", "בו", "ולא", "נבכה"]) ∧
    (shouldWeep true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 6 = ["כיון", "שהגיעו", "להר", "הצופים", "קרעו", "בגדיהם"]) ∧
    (rendGarments true true = true ∧ rendGarments false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FoxFromTheHolyOfHolies
