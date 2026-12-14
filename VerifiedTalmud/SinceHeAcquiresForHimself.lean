import VerifiedTalmud.Catalog
/-! 8a:7–8. Since each acquires for himself, he acquires for his partner too; an agent sent to steal acquires nothing for the sender. The first flag is acting for himself as well; the second acting for another. Since the deaf-mute acquires, the competent person acquires too, by the reasoning “since” (miggo); the Gemara later revises this. The first flag is the deaf-mute’s acquisition; the second the miggo reasoning. -/
namespace Talmud.SinceHeAcquiresForHimself
open Catalog

def paragraph7 : List String := ["תדע", "שאילו", "אמר", "לשלוחו", "צא", "וגנוב", "לי", "וגנב", "פטור", "ושותפין", "שגנבו", "חייבין", "מאי", "טעמא", "לאו", "משום", "דאמרינן", "מגו", "דזכי", "לנפשיה", "זכי", "נמי", "לחבריה", "ש\"מ"]
def paragraph8 : List String := ["אמר", "רבא", "השתא", "דאמרת", "אמרינן", "מגו", "חרש", "ופקח", "שהגביהו", "מציאה", "מתוך", "שקנה", "חרש", "קנה", "פקח"]

def words : List String := paragraph7 ++ paragraph8
abbrev acquiresFor (forHimselfToo forOther : Bool) := forHimselfToo && forOther
abbrev competentGets (deafGets miggo : Bool) := deafGets && miggo

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 3 = ["ושותפין", "שגנבו", "חייבין"]) ∧
    (acquiresFor true o = o ∧ acquiresFor false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 5 = ["מתוך", "שקנה", "חרש", "קנה", "פקח"]) ∧
    (competentGets d true = d ∧ competentGets d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SinceHeAcquiresForHimself
