import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7a:3–4. The first flag marks mercy overcoming anger, the second conduct by the attribute of mercy. Together they bring God to act beyond the letter of the law. In the Holy of Holies Rabbi Yishmael ben Elisha was asked “Yishmael my son, bless Me”, and he answered with the same prayer. -/
namespace Talmud.MercyOverAnger
open Catalog

def paragraph3 : List String := ["אמר", "רב", "זוטרא", "בר", "טוביה", "אמר", "רב", "יה\"ר", "מלפני", "שיכבשו", "רחמי", "את", "כעסי", "ויגולו", "רחמי", "על", "מדותי", "ואתנהג", "עם", "בני", "במדת", "רחמים", "ואכנס", "להם", "לפנים", "משורת", "הדין."]
def paragraph4 : List String := ["תניא", "א\"ר", "ישמעאל", "בן", "אלישע", "פעם", "אחת", "נכנסתי", "להקטיר", "קטורת", "לפני", "ולפנים", "וראיתי", "אכתריאל", "יה", "ה'", "צבאות", "שהוא", "יושב", "על", "כסא", "רם", "ונשא", "ואמר", "לי", "ישמעאל", "בני", "ברכני", "אמרתי", "לו", "יה\"ר", "מלפניך", "שיכבשו", "רחמיך", "את", "כעסך", "ויגולו", "רחמיך", "על", "מדותיך", "ותתנהג", "עם", "בניך", "במדת", "הרחמים", "ותכנס", "להם", "לפנים", "משורת", "הדין", "ונענע", "לי", "בראשו", "וקמ\"ל", "שלא", "תהא", "ברכת", "הדיוט", "קלה", "בעיניך"]

def words : List String := paragraph3 ++ paragraph4
abbrev beyondTheLaw (mercyConquersAnger attributeOfMercy : Bool) : Bool := mercyConquersAnger && attributeOfMercy
abbrev askedToBless (p : Person) : Bool := decide (p = «rabbi-yishmael-b-elisha»)

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 1).take 4 = ["רב", "זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "יה\"ר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 29).take 3 = ["ישמעאל", "בן", "אלישע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 4 = ["שיכבשו", "רחמי", "את", "כעסי"]) ∧
    (beyondTheLaw true true = true ∧ beyondTheLaw false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 52).take 3 = ["ישמעאל", "בני", "ברכני"]) ∧
    (askedToBless «rabbi-yishmael-b-elisha» = true ∧ ∀ p : Person, askedToBless p = true → p = «rabbi-yishmael-b-elisha») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.MercyOverAnger
