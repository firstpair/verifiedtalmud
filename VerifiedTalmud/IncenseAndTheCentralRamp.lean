import VerifiedTalmud.Catalog
/-! 45a:3–6. Count the ordinary preparation as one grinding stage and the additional refinement as a second. Use today for the Day of Atonement. The same honor rationale recurs in the washing discussion. -/
namespace Talmud.IncenseAndTheCentralRamp
open Catalog

def paragraph3 : List String := ["בכל", "יום", "מקריב", "פרס", "שחרית", "וכו'", "בכל", "יום", "היתה", "דקה", "והיום", "דקה", "מן", "הדקה", "תנו", "רבנן", "דקה", "מה", "ת\"ל", "והלא", "כבר", "נאמר", "(שמות", "ל,", "לו)", "ושחקת", "ממנה", "הדק", "אלא", "להביא", "דקה", "מן", "הדקה"]
def paragraph4 : List String := ["בכל", "יום", "כהנים", "עולין", "במזרחו", "של", "כבש", "דאמר", "מר", "כל", "פינות", "שאתה", "פונה", "לא", "יהו", "אלא", "דרך", "ימין", "למזרח"]
def paragraph5 : List String := ["והיום", "(עולין)", "באמצע", "(ויורדין)", "באמצע", "מאי", "טעמא", "משום", "כבודו", "דכהן", "גדול"]
def paragraph6 : List String := ["בכל", "יום", "כהן", "[גדול]", "מקדש", "ידיו", "ורגליו", "מן", "הכיור", "וכו'", "מאי", "טעמא", "משום", "כבודו", "של", "כהן", "גדול"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
inductive Lane where | east | middle deriving DecidableEq
open Lane
abbrev route (today : Bool) := if today then middle else east
abbrev grindings (today : Bool) := if today then 2 else 1

theorem textualCase  :
    ((words.drop 6).take 8 = ["בכל", "יום", "היתה", "דקה", "והיום", "דקה", "מן", "הדקה"] ∧
     (words.drop 25).take 8 = ["ושחקת", "ממנה", "הדק", "אלא", "להביא", "דקה", "מן", "הדקה"]) ∧
    (grindings true = grindings false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 33).take 7 = ["בכל", "יום", "כהנים", "עולין", "במזרחו", "של", "כבש"] ∧
     (words.drop 52).take 5 = ["והיום", "(עולין)", "באמצע", "(ויורדין)", "באמצע"] ∧
     (words.drop 75).take 5 = ["משום", "כבודו", "של", "כהן", "גדול"]) ∧
    (route t = middle ↔ grindings t = 2) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IncenseAndTheCentralRamp
