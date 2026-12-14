import VerifiedTalmud.Catalog
/-! 29b:10–11. The verse joins their wine to their offerings; the first flag marks that likeness. The verse calls it “offerings of the dead”; the second flag marks that likeness to the dead. -/
namespace Talmud.WineLikeOfferingOfferingLikeTheDead
open Catalog

def paragraph10 : List String := ["גמ׳", "יין", "מנלן", "אמר", "רבה", "בר", "אבוה", "אמר", "קרא", "(דברים", "לב,", "לח)", "אשר", "חלב", "זבחימו", "יאכלו", "ישתו", "יין", "נסיכם", "מה", "זבח", "אסור", "בהנאה", "אף", "יין", "נמי", "אסור", "בהנאה"]
def paragraph11 : List String := ["זבח", "גופיה", "מנלן", "דכתיב", "(תהלים", "קו,", "כח)", "ויצמדו", "לבעל", "פעור", "ויאכלו", "זבחי", "מתים", "מה", "מת", "אסור", "בהנאה", "אף", "זבח", "נמי", "אסור", "בהנאה"]

def words : List String := paragraph10 ++ paragraph11
abbrev forbiddenBenefit (likeOffering likeDead : Bool) := likeOffering || likeDead

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 3).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 19).take 9 = ["מה", "זבח", "אסור", "בהנאה", "אף", "יין", "נמי", "אסור", "בהנאה"]) ∧
    (forbiddenBenefit true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 41).take 9 = ["מה", "מת", "אסור", "בהנאה", "אף", "זבח", "נמי", "אסור", "בהנאה"]) ∧
    (forbiddenBenefit o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WineLikeOfferingOfferingLikeTheDead
