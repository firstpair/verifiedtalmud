import VerifiedTalmud.Catalog
/-! 3b:14–17. The first flag marks that the other person owes the same kind of offering, the second that the slaughter deviated from the owner. Slaughtered for one owing a sin offering it is unfit, for one owing a burnt offering fit: deviation ruins only within its own kind. Rav Ḥaviva sets this against the baraita on the interior of an interior. “Whose interior” is written four times in Leviticus 11:33: one for the law itself, one for a verbal analogy, one for “this interior and not another’s”, and one left for “not the interior of the interior”. -/
namespace Talmud.FourTimesWhoseInterior
open Catalog

def paragraph14 : List String := ["רב", "חביבא", "רמי", "שינוי", "בעלים", "אתוך", "תוכו", "ומשני"]
def paragraph15 : List String := ["ומי", "אמר", "רב", "חטאת", "ששחטה", "על", "מי", "שמחוייב", "[חטאת", "פסולה", "על", "מי", "שמחוייב]", "עולה", "כשירה", "אלמא", "דמינה", "מחריב", "בה", "לאו", "מינה", "לא", "מחריב", "בה"]
def paragraph16 : List String := ["והתניא", "תוכו", "ולא", "תוך", "תוכו", "אפילו", "כלי", "שטף", "מציל"]
def paragraph17 : List String := ["ומשני", "ארבעה", "תוכו", "כתיבי", "(תוכו)", "תוך", "תוכו", "תוך", "תוכו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev ruinsOffering (sameKind deviated : Bool) : Bool := sameKind && deviated
abbrev uses (assigned spare : Nat) : Nat := assigned + spare

def inPassage (p : Person) : Bool :=
  if p = «rav-haviva» then decide ((words.drop 0).take 2 = ["רב", "חביבא"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-haviva» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 8 = ["דמינה", "מחריב", "בה", "לאו", "מינה", "לא", "מחריב", "בה"]) ∧
    (ruinsOffering s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Nat) :
    (inPassage «rav-haviva» = true ∧
     inPassage «rav» = true ∧
     (words.drop 42).take 3 = ["ארבעה", "תוכו", "כתיבי"]) ∧
    (a = 3 → uses a 1 = 4) := by
  refine ⟨by decide, ?_⟩
  unfold uses
  omega

end Talmud.FourTimesWhoseInterior
