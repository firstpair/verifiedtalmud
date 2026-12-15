import VerifiedTalmud.Catalog
/-! 71b:14–16. The uncovering of the corona was not commanded to Abraham, and Joshua was told to circumcise “again”. The first flag is that uncovering had been commanded before; the second that the men were already circumcised. Rabba bar Yitzḥak is left unnamed: the catalog sends this spelling to Rabba bar Toviya bar Yitzḥak, which may be a different man. Then “again” would mean nothing; it refers to uncovering, needed by men already circumcised because uncovering had not been commanded before. -/
namespace Talmud.UncoveringNotGivenToAbraham
open Catalog

def paragraph14 : List String := ["אמר", "רבה", "בר", "יצחק", "אמר", "רב", "לא", "ניתנה", "פריעת", "מילה", "לאברהם", "אבינו", "שנאמר", "(יהושע", "ה,", "ב)", "בעת", "ההיא", "אמר", "ה'", "אל", "יהושע", "עשה", "לך", "חרבות", "צורים", "וגו'"]
def paragraph15 : List String := ["ודלמא", "הנך", "דלא", "מהול", "דכתיב", "(יהושע", "ה,", "ה)", "כי", "מולים", "היו", "כל", "העם", "היוצאים", "וכל", "העם", "הילודים", "וגו'"]
def paragraph16 : List String := ["א\"כ", "מאי", "שוב", "אלא", "לאו", "לפריעה", "ומאי", "שנית"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev secondCircumcisionNeeded (uncoveringGivenEarlier circumcised : Bool) := circumcised && !uncoveringGivenEarlier

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 2 = ["אמר", "רב"]) else
  if p = «abraham» then decide ((words.drop 10).take 1 = ["לאברהם"]) else
  if p = «joshua» then decide ((words.drop 21).take 1 = ["יהושע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abraham» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 6).take 6 = ["לא", "ניתנה", "פריעת", "מילה", "לאברהם", "אבינו"]) ∧
    (secondCircumcisionNeeded false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abraham» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 45).take 6 = ["א\"כ", "מאי", "שוב", "אלא", "לאו", "לפריעה"]) ∧
    (secondCircumcisionNeeded true c = false ∧ secondCircumcisionNeeded false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UncoveringNotGivenToAbraham
