import VerifiedTalmud.Catalog
/-! 23b:5. Use the four intervals of eight parasangs in the preceding discussion. A positive detour models the effect of losing a direct road. Rav Naḥman bar Yitzḥak cites Lamentations. Assume the original intervals unchanged and assign all additional travel to the detour. -/
namespace Talmud.FromBlockedRoadsToLongerPaths
open Catalog

def words : List String := ["דכתיב", "(הושע", "ב,", "ח)", "לכן", "הנני", "שך", "את", "דרכך", "בסירים", "רב", "נחמן", "בר", "יצחק", "אמר", "מהכא", "דכתיב", "(איכה", "ג,", "ט)", "נתיבותי", "עוה:"]

abbrev journey1349 (intervals detour : Nat) := intervals * 8 + detour

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 10).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 4).take 6 = ["לכן", "הנני", "שך", "את", "דרכך", "בסירים"]) ∧
    (32 < journey1349 4 d ↔ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold journey1349
  omega

theorem consequence (n d : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 20).take 2 = ["נתיבותי", "עוה:"]) ∧
    (journey1349 n d - journey1349 n 0 = d) := by
  refine ⟨by decide, ?_⟩
  unfold journey1349
  omega

end Talmud.FromBlockedRoadsToLongerPaths
