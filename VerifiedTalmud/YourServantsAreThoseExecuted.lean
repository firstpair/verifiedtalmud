import VerifiedTalmud.Catalog
/-! 47a:19–20. The first flag says the person was liable to death, the second that he was executed. Those liable who were killed are called Your servants, which shows that execution atones. The function gives who objects when the comparison is made: Abaye does, and without a comparison there is no objection. -/
namespace Talmud.YourServantsAreThoseExecuted
open Catalog

def paragraph19 : List String := ["תדע", "דכתיב", "(תהלים", "עט,", "א)", "מזמור", "לאסף", "אלהים", "באו", "גוים", "בנחלתך", "טמאו", "את", "היכל", "קדשך", "[וגו']", "נתנו", "את", "נבלת", "עבדיך", "מאכל", "לעוף", "השמים", "בשר", "חסידיך", "לחיתו", "ארץ", "מאי", "עבדיך", "ומאי", "חסידיך", "לאו", "חסידיך", "חסידיך", "ממש", "עבדיך", "הנך", "דמחייבי", "דינא", "דמעיקרא", "וכיון", "דאיקטול", "קרי", "להו", "עבדיך"]
def paragraph20 : List String := ["אמר", "ליה", "אביי", "מי", "קא", "מדמית"]

def words : List String := paragraph19 ++ paragraph20
abbrev calledServant (liable executed : Bool) : Bool := liable && executed
abbrev challenger (comparing : Bool) : Option Person := if comparing then some «abaye» else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 47).take 1 = ["אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 35).take 10 = ["עבדיך", "הנך", "דמחייבי", "דינא", "דמעיקרא", "וכיון", "דאיקטול", "קרי", "להו", "עבדיך"]) ∧
    (calledServant true e = e ∧ calledServant false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 45).take 6 = ["אמר", "ליה", "אביי", "מי", "קא", "מדמית"]) ∧
    (challenger true = some «abaye» ∧ challenger false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YourServantsAreThoseExecuted
