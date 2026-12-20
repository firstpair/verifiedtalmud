import VerifiedTalmud.Catalog
/-! 14b:1, 14b:4, 14b:5, 14b:6. Use Rav Naḥman’s distinction between parchment and the divine names for a reference to the Torah. The contents include the names regardless of position. In the reading with all clauses on the ground, evaluate the two references separately. Adding the bare reference contributes no further case. In the reading that places the second clause in the hand, holding suffices even with the short form. Characterize all cases equivalent to explicit mention. For sleep compare a formulation supplying the eyes as an object and the alternative invoking a rabbinic restriction. Model only the existence of a restriction, leaving its source separate. -/
namespace Talmud.AReferenceToTheScroll
open Catalog

def paragraph1 : List String := ["תניא", "הנודר", "בתורה", "לא", "אמר", "כלום", "במה", "שכתוב", "בה", "דבריו", "קיימין", "בה", "ובמה", "שכתוב", "בה", "דבריו", "קיימין"]
def paragraph4 : List String := ["ואיבעית", "אימא", "דמחתא", "על", "ארעא", "והא", "קא", "משמע", "לן", "דאף", "על", "גב", "דמחתא", "על", "ארעא", "כיוון", "דאמר", "במה", "שכתוב", "בה", "מהני", "וזו", "ואין", "צריך", "לומר", "זו", "קתני"]
def paragraph5 : List String := ["ואי", "בעית", "אימא", "כולה", "מציעתא", "נמי", "דנקיט", "ליה", "בידיה", "והא", "קא", "משמע", "לן", "כיוון", "דנקיט", "ליה", "בידיה", "אף", "על", "גב", "דלא", "אמר", "אלא", "בה", "כמאן", "דאמר", "במה", "שכתוב", "בה", "דמי:"]
def paragraph6 : List String := ["מתני׳", "קונם", "שאני", "ישן", "שאני", "מדבר", "שאני", "מהלך", "האומר", "לאשה", "קונם", "שאני", "משמשך", "הרי", "זה", "בלא", "יחל", "דברו:"]
def context14bp3 : List String := ["אמר", "רב", "נחמן", "לא", "קשיא", "הא", "דמחתא", "אורייתא", "אארעא", "הא", "דנקיט", "לה", "בידיה", "מחתא", "על", "ארעא", "דעתיה", "אגווילי", "נקט", "לה", "בידיה", "דעתיה", "על", "האזכרות", "שבה"]
def context15ap2 : List String := ["תנן", "קונם", "שאני", "ישן", "שאני", "מהלך", "שאני", "מדבר", "וכו'", "היכי", "דמי", "אילימא", "כדקתני", "שאני", "ישן", "מי", "הוי", "נדרא", "והתנן", "חומר", "בשבועות", "שהשבועות", "חלות", "על", "דבר", "שיש", "בו", "ממש", "ועל", "דבר", "שאין", "בו", "ממש", "מה", "שאין", "כן", "בנדרים", "ושינה", "דבר", "שאין", "בו", "ממש", "הוא", "אלא", "דאמר", "קונם", "עיני", "בשינה"]
def context15ap7 : List String := ["רבינא", "אמר", "לעולם", "כדקתני", "ומאי", "בל", "יחל", "מדרבנן"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph6

def scroll (held contents : Bool) := held || contents
def consequence (object enactment : Bool) := object || enactment

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context14bp3.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem clauses (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (context14bp3.drop 18).take 7 = ["נקט", "לה", "בידיה", "דעתיה", "על", "האזכרות", "שבה"] ∧
     (words.drop 2).take 9 = ["בתורה", "לא", "אמר", "כלום", "במה", "שכתוב", "בה", "דבריו", "קיימין"]) ∧
    (scroll h true ≠ scroll h false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem ground (c : Bool) :
    ((words.drop 32).take 6 = ["כיוון", "דאמר", "במה", "שכתוב", "בה", "מהני"]) ∧
    ((scroll false c || scroll false false) = scroll false c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem held (h c : Bool) :
    ((words.drop 61).take 13 = ["אף", "על", "גב", "דלא", "אמר", "אלא", "בה", "כמאן", "דאמר", "במה", "שכתוב", "בה", "דמי:"]) ∧
    (scroll h c = scroll false true ↔ h = true ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

theorem action (obj r : Bool) :
    ((context15ap2.drop 37).take 6 = ["ושינה", "דבר", "שאין", "בו", "ממש", "הוא"] ∧
     (context15ap7.drop 7).take 1 = ["מדרבנן"] ∧
     (words.drop 75).take 7 = ["קונם", "שאני", "ישן", "שאני", "מדבר", "שאני", "מהלך"]) ∧
    (consequence obj r ≠ obj ↔ r = true ∧ obj = false) := by
  refine ⟨by decide, ?_⟩
  cases obj <;> cases r <;> decide

end Talmud.AReferenceToTheScroll
