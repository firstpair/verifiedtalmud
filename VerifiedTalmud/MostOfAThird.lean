import VerifiedTalmud.Catalog
/-! 25b:7. Let w be the whole, t a third of it and m more than half of that third. Use the same quantities. -/
namespace Talmud.MostOfAThird
open Catalog

def words : List String := ["רבא", "כי", "הוה", "אתא", "לדגלת", "א\"ל", "לבר", "אבין", "קום", "אימא", "מילתא", "קאי", "ואמר", "באו", "רוב", "שלישית", "במים", "זכור", "ורחם", "תעינו", "מאחריך", "כאשה", "מבעלה", "אל", "תזניחנו", "כאות", "מי", "מרה"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (t w m : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["באו", "רוב", "שלישית", "במים"]) ∧
    (t*3 = w → m*2 > t → m*6 > w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t w : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["רבא", "כי", "הוה", "אתא", "לדגלת"]) ∧
    (t*3 = w → t ≤ w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MostOfAThird
