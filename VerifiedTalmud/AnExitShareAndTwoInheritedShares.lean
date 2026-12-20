import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 117a:1. Under Rabbi Yoshiya’s starting rule, Zelophehad contributes his own entitlement and a double share through Hepher. Count titles for the daughters together without assuming equal plot sizes. In Rabbi’s illustration one entrant receives one portion and two entrants receive two before the branches pool and divide equally. Measure each original portion in two half-units. -/
namespace Talmud.AnExitShareAndTwoInheritedShares
open Catalog

def words : List String := ["גמ׳", "תנן", "כמאן", "דאמר", "ליוצאי", "מצרים", "נתחלקה", "הארץ"]
def context116bp4 : List String := ["מתני׳", "בנות", "צלפחד", "נטלו", "ג'", "חלקים", "בנחלה", "חלק", "אביהן", "שהיה", "עם", "יוצאי", "מצרים", "וחלקו", "עם", "אחיו", "בנכסי", "חפר", "ושהיה", "בכור", "נוטל", "שני", "חלקים:"]
def context117ap2 : List String := ["דתניא", "ר'", "יאשיה", "אומר", "ליוצאי", "מצרים", "נתחלקה", "הארץ", "שנא'", "(במדבר", "כו,", "נה)", "לשמות", "מטות", "אבותם", "ינחלו", "אלא", "מה", "אני", "מקיים", "(במדבר", "כו,", "נג)", "לאלה", "תחלק", "הארץ", "בנחלה", "לאלה", "כאלה", "להוציא", "את", "הטפלים"]
def context117ap3 : List String := ["ר'", "יונתן", "אומר", "לבאי", "הארץ", "נתחלקה", "הארץ", "שנאמר", "לאלה", "תחלק", "הארץ", "בנחלה", "אלא", "מה", "אני", "מקיים", "לשמות", "מטות", "אבותם", "ינחלו", "משונה", "נחלה", "זו", "מכל", "נחלות", "שבעולם", "שכל", "נחלות", "שבעולם", "חיין", "יורשין", "מתים", "וכאן", "מתים", "יורשין", "חיין"]
def context117ap4 : List String := ["אמר", "רבי", "אמשול", "לך", "משל", "למה", "הדבר", "דומה", "לשני", "אחין", "כהנים", "שהיו", "בעיר", "אחת", "לאחד", "יש", "לו", "בן", "אחד", "ואחד", "יש", "לו", "שני", "בנים", "והלכו", "לגורן", "זה", "שיש", "לו", "בן", "אחד", "נוטל", "חלק", "אחד", "וזה", "שיש", "לו", "שני", "בנים", "נוטל", "שני", "חלקים", "ומחזירין", "אצל", "אביהן", "וחוזרין", "וחולקין", "בשוה"]


def byBranch (own inherited : Nat) := own + 2*inherited

def inPassage (p : Person) : Bool :=
  if p = «zelophehad» then decide ((context116bp4.drop 1).take 2 = ["בנות", "צלפחד"]) else
  if p = «hepher-father-of-zelophehad» then decide ((context116bp4.drop 16).take 2 = ["בנכסי", "חפר"]) else
  if p = «rabbi-yoshiah» then decide ((context117ap2.drop 2).take 2 = ["יאשיה", "אומר"]) else
  if p = «rabbi-yonatan» then decide ((context117ap3.drop 1).take 2 = ["יונתן", "אומר"]) else
  if p = «rabi» then decide ((context117ap4.drop 0).take 2 = ["אמר", "רבי"]) else
  false

theorem threeUnits (own share : Nat) :
    (inPassage «zelophehad» = true ∧
     inPassage «hepher-father-of-zelophehad» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 2).take 6 = ["כמאן", "דאמר", "ליוצאי", "מצרים", "נתחלקה", "הארץ"]) ∧
    (byBranch 1 1 = 3 ∧ byBranch own share = own + share + share) := by
  refine ⟨by decide, ?_⟩
  unfold byBranch
  omega

theorem alternative (x y : Nat) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 4 = ["ליוצאי", "מצרים", "נתחלקה", "הארץ"]) ∧
    (x = 2 → y = 4 → x+y = 2*3 ∧ x < 3 ∧ 3 < y) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AnExitShareAndTwoInheritedShares
