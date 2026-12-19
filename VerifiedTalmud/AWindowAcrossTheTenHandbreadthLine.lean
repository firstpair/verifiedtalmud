import VerifiedTalmud.Catalog
/-! 76a:11–12. The preceding discussion distinguishes the opening criterion from Rabban Shimon ben Gamliel’s rule for small gaps. Require the four-by-four opening independently of its lower edge. With integer handbreadths assume the bottom is below ten and the top extends above it. Even in this straddling case joining is optional, subject to the dimensions. -/
namespace Talmud.AWindowAcrossTheTenHandbreadthLine
open Catalog

def paragraph11 : List String := ["פחות", "מד'", "וכו':", "פשיטא", "כיון", "דאמר", "ד'", "על", "ד'", "בתוך", "עשרה", "ממילא", "אנא", "ידענא", "דפחות", "מד'", "ולמעלה", "מי'", "לא"]
def paragraph12 : List String := ["הא", "קמ\"ל", "טעמא", "דכוליה", "למעלה", "מי'", "אבל", "מקצתו", "בתוך", "י'", "מערבין", "שנים", "ואם", "רצו", "מערבין", "אחד"]

def words : List String := paragraph11 ++ paragraph12
def context76ap10 : List String := ["אפי'", "תימא", "כרבנן", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרשב\"ג", "אלא", "לענין", "לבודין", "אבל", "לענין", "פתחא", "אפי'", "רבנן", "מודו", "דאי", "איכא", "ד'", "על", "ד'", "חשיב", "ואי", "לא", "לא", "חשיב:"]
def context76ap13 : List String := ["תנינא", "להא", "דת\"ר", "כולו", "למעלה", "מי'", "ומקצתו", "בתוך", "עשרה", "כולו", "בתוך", "י'", "ומקצתו", "למעלה", "מי'", "מערבין", "שנים", "ואם", "רצו", "מערבין", "אחד"]
def optionToJoin (width height bottom : Nat) := 4 ≤ width ∧ 4 ≤ height ∧ bottom < 10
def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context76ap10.drop 9).take 1 = ["דרשב\"ג"]) else
  false

theorem textualCase (w h b : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 3 = ["פחות", "מד'", "וכו':"] ∧
     (words.drop 6).take 5 = ["ד'", "על", "ד'", "בתוך", "עשרה"]) ∧
    (w < 4 ∨ h < 4 → ¬ optionToJoin w h b) := by
  refine ⟨by decide, ?_⟩
  unfold optionToJoin
  omega

theorem consequence (b h w : Nat) :
    ((words.drop 21).take 4 = ["טעמא", "דכוליה", "למעלה", "מי'"] ∧
     (words.drop 25).take 4 = ["אבל", "מקצתו", "בתוך", "י'"] ∧
     (words.drop 31).take 4 = ["ואם", "רצו", "מערבין", "אחד"]) ∧
    (((context76ap13.drop 3).take 6 = ["כולו", "למעלה", "מי'", "ומקצתו", "בתוך", "עשרה"]) ∧ (b < 10 → 10 < b + h → (optionToJoin w h b ↔ 4 ≤ w ∧ 4 ≤ h))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold optionToJoin
  omega

end Talmud.AWindowAcrossTheTenHandbreadthLine
