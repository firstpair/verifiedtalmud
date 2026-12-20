import VerifiedTalmud.Catalog
/-! 40a:5. Use Rava’s alternatives of two witnesses for acquisition and three for the proposed court act. Two excludes the latter explanation. Outside court, contrast an ordinary acquisition with the preceding admission. Presumed authorization changes the result exactly when an express direction is absent. -/
namespace Talmud.WritingAfterAcquisition
open Catalog

def words : List String := ["בתר", "דבעי", "הדר", "פשטא", "לעולם", "לאו", "כמעשה", "בית", "דין", "דמי", "והכא", "טעמא", "מאי", "דאינו", "צריך", "לומר", "כתובו", "משום", "דסתם", "קנין", "לכתיבה", "עומד"]
def context40ap4 : List String := ["אמר", "רבא", "אי", "קשיא", "לי", "הא", "קשיא", "לי", "האי", "קנין", "היכי", "דמי", "אי", "כמעשה", "בית", "דין", "דמי", "ליבעי", "תלתא", "אי", "לא", "כמעשה", "בית", "דין", "דמי", "אמאי", "אינו", "צריך", "לומר", "כתובו"]
def context40ap2 : List String := ["הודאה", "בפני", "שנים", "וצריך", "לומר", "כתובו", "קנין", "בפני", "שנים", "ואינו", "צריך", "לומר", "כתובו", "וקיום", "שטרות", "בשלשה"]


def witnesses (court : Bool) : Nat := if court then 3 else 2
def writable (court ordinaryKinyan instructed : Bool) := court || ordinaryKinyan || instructed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context40ap4.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem notCourt (court : Bool) :
    (inPassage «rava» = true ∧
     (context40ap2.drop 6).take 7 = ["קנין", "בפני", "שנים", "ואינו", "צריך", "לומר", "כתובו"] ∧
     (words.drop 4).take 6 = ["לעולם", "לאו", "כמעשה", "בית", "דין", "דמי"]) ∧
    ((witnesses court = 2 ↔ court = false)) := by
  refine ⟨by decide, ?_⟩
  cases court <;> decide

theorem presumption (order : Bool) :
    (inPassage «rava» = true ∧
     (context40ap2.drop 6).take 7 = ["קנין", "בפני", "שנים", "ואינו", "צריך", "לומר", "כתובו"] ∧
     (words.drop 17).take 5 = ["משום", "דסתם", "קנין", "לכתיבה", "עומד"]) ∧
    ((writable false true order ≠ writable false false order ↔ order = false)) := by
  refine ⟨by decide, ?_⟩
  cases order <;> decide

end Talmud.WritingAfterAcquisition
