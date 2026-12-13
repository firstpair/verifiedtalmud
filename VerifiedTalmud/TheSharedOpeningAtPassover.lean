import VerifiedTalmud.Catalog
/-! 8b:2. In the first teaching discussed by Rav Naḥman bar Yitzḥak, the accessible part and the remainder left for annulment together account for the full length. Against Pelimo’s complete exemption in the case of danger, the first teaching assigns a positive inspection length exactly when both the opening and reach have positive length. -/
namespace Talmud.TheSharedOpeningAtPassover
open Catalog

def words : List String := ["ר\"נ", "בר", "יצחק", "אמר", "משום", "סכנת", "הנכרים", "ופלימו", "היא", "דתני'", "חור", "שבין", "יהודי", "לארמאי", "בודק", "עד", "מקום", "שידו", "מגעת", "והשאר", "מבטלו", "בלבו", "פלימו", "אמר", "כל", "עצמו", "אינו", "בודק", "מפני", "הסכנה"]

def inspected (span reach : Nat) := min span reach

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (n r : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 10).take 12 = ["חור", "שבין", "יהודי", "לארמאי", "בודק", "עד", "מקום", "שידו", "מגעת", "והשאר", "מבטלו", "בלבו"]) ∧
    (inspected n r + (n-r) = n) := by
  refine ⟨by decide, ?_⟩
  unfold inspected
  omega

theorem consequence (n r : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 22).take 8 = ["פלימו", "אמר", "כל", "עצמו", "אינו", "בודק", "מפני", "הסכנה"]) ∧
    (0 < inspected n r ↔ 0 < n ∧ 0 < r) := by
  refine ⟨by decide, ?_⟩
  unfold inspected
  omega

end Talmud.TheSharedOpeningAtPassover
