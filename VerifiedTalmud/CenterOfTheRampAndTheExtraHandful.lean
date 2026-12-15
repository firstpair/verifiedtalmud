import VerifiedTalmud.Catalog
/-! 43b:13–14. Count ordinary portions and additional handfuls separately to avoid assuming a conversion of units. Center denotes both ascent and descent in the middle. The special day is Yom Kippur. -/
namespace Talmud.CenterOfTheRampAndTheExtraHandful
open Catalog

def paragraph13 : List String := ["בכל", "יום", "מקריב", "פרס", "בשחרית", "ופרס", "בין", "הערבים", "והיום", "מוסיף", "מלא", "חפניו", "בכל", "יום", "היתה", "דקה", "והיום", "דקה", "מן", "הדקה"]
def paragraph14 : List String := ["בכל", "יום", "כהנים", "עולין", "במזרחו", "של", "כבש", "ויורדין", "במערבו", "והיום", "כ\"ג", "עולה", "באמצע", "ויורד", "באמצע", "ר'", "יהודה", "אומר", "לעולם", "כהן", "גדול", "עולה", "באמצע", "ויורד", "באמצע"]

def words : List String := paragraph13 ++ paragraph14
abbrev incense (special : Bool) : Nat × Nat := (2, if special then 1 else 0)
abbrev center (yehuda special : Bool) := yehuda || special

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 35).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 12 = ["בכל", "יום", "מקריב", "פרס", "בשחרית", "ופרס", "בין", "הערבים", "והיום", "מוסיף", "מלא", "חפניו"]) ∧
    ((incense d).1 = 2 ∧ ((incense d).2 = 1 ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 6 = ["והיום", "כ\"ג", "עולה", "באמצע", "ויורד", "באמצע"] ∧
     (words.drop 35).take 10 = ["ר'", "יהודה", "אומר", "לעולם", "כהן", "גדול", "עולה", "באמצע", "ויורד", "באמצע"]) ∧
    (center true d ≠ center false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CenterOfTheRampAndTheExtraHandful
