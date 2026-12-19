import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4a:5–7. In reconstructing Rabbi Ḥiyya’s argument hold the claim and denial fixed. For one witness the oath concerns the very part attested. Admission supplies a model of swearing on the disputed balance, the result proposed for paired testimony. Test the objection against Rav Idi bar Avin’s report from Rav Ḥisda immediately following it. In the comparison of a loan and a deposit, contradiction disqualifies for testimony only in the deposit case. -/
namespace Talmud.TwoBasesForASwornDenial
open Catalog

def paragraph5 : List String := ["מה", "לעד", "אחד", "שכן", "על", "מה", "שמעיד", "הוא", "נשבע", "תאמר", "בעדים", "שעל", "מה", "שכפר", "הוא", "נשבע", "פיו", "יוכיח"]
def paragraph6 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שעל", "ידי", "טענה", "וכפירה", "הן", "באין", "ונשבע", "אף", "אני", "אביא", "עדים", "שעל", "ידי", "טענה", "וכפירה", "הם", "באין", "ונשבע"]
def paragraph7 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "לא", "הוחזק", "כפרן", "תאמר", "בעדים", "שכן", "הוחזק", "כפרן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def context4ap10 : List String := ["הא", "לא", "קשיא", "רבי", "חייא", "תורת", "הזמה", "לא", "פריך"]
def context4ap8 : List String := ["ובעדים", "מי", "הוחזק", "כפרן", "והאמר", "רב", "אידי", "בר", "אבין", "אמר", "רב", "חסדא", "הכופר", "במלוה", "כשר", "לעדות", "בפקדון", "פסול", "לעדות"]
inductive Proof where
  | admission | single | pair
  deriving DecidableEq
def swornOnDenial (x : Proof) := x != .single
def disqualified (contradicted deposit : Bool) := contradicted && deposit
def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((context4ap10.drop 3).take 2 = ["רבי", "חייא"]) else
  if p = «rav-idi-bar-avin-unspecified» then decide ((context4ap8.drop 5).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  if p = «rav-chisda» then decide ((context4ap8.drop 10).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (p : Proof) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 3).take 6 = ["שכן", "על", "מה", "שמעיד", "הוא", "נשבע"] ∧
     (words.drop 16).take 2 = ["פיו", "יוכיח"] ∧
     (words.drop 33).take 7 = ["שעל", "ידי", "טענה", "וכפירה", "הן", "באין", "ונשבע"]) ∧
    (swornOnDenial p = swornOnDenial .pair ↔ p = .admission ∨ p = .pair) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-idi-bar-avin-unspecified» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 55).take 4 = ["שכן", "לא", "הוחזק", "כפרן"] ∧
     (words.drop 59).take 5 = ["תאמר", "בעדים", "שכן", "הוחזק", "כפרן"]) ∧
    (((context4ap8.drop 12).take 7 = ["הכופר", "במלוה", "כשר", "לעדות", "בפקדון", "פסול", "לעדות"]) ∧ (disqualified c true ≠ disqualified c false ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoBasesForASwornDenial
