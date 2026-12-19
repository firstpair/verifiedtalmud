import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 104b:3. Under the reported customs compare a tripled inscription in Neharbela to Rabbi Yosei’s doubled figure, assuming no extra undertaking. Ravina challenges Mareimar. Under the resolution at 104b:4 a separate acquisition supports collecting the increment. It changes the amount exactly for a positive increment. -/
namespace Talmud.DowryInNeharbela
open Catalog

def words : List String := ["נהרבלאי", "גבו", "תילתא", "מרימר", "מגבי", "נמי", "שבחא"]

def context104bp3 : List String := ["נהרבלאי", "גבו", "תילתא", "מרימר", "מגבי", "נמי", "שבחא"]
def context104bp2 : List String := ["ר'", "יוסי", "היה", "דורש", "לשון", "הדיוט", "דתניא", "רבי", "יוסי", "אומר", "מקום", "שנהגו", "לעשות", "כתובה", "מלוה", "גובה", "מלוה", "לכפול", "גובה", "מחצה"]
def context104bp4 : List String := ["א\"ל", "רבינא", "למרימר", "והתניא", "לכפול", "גובה", "מחצה", "לא", "קשיא", "הא", "דקני", "מיניה", "הא", "דלא", "קני", "מיניה"]
def payable (acquired : Bool) (base extra : Nat) := if acquired then base+extra else base
def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((context104bp3.drop 3).take 1 = ["מרימר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context104bp2.drop 7).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «ravina-(i)» then decide ((context104bp4.drop 1).take 2 = ["רבינא", "למרימר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["נהרבלאי", "גבו", "תילתא"]) ∧
    ((3*n)/3 = (2*n)/2 ∧ (3*n)/3 = n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n e : Nat) :
    (inPassage «mareimar» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 4 = ["מרימר", "מגבי", "נמי", "שבחא"]) ∧
    (((context104bp4.drop 9).take 7 = ["הא", "דקני", "מיניה", "הא", "דלא", "קני", "מיניה"]) ∧ (payable true n e ≠ payable false n e ↔ 0 < e)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [payable]
  omega

end Talmud.DowryInNeharbela
