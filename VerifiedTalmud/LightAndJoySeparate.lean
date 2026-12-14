import VerifiedTalmud.Catalog
/-! 15a:2. The flags record the two descriptions in the verse. Rav Naḥman bar Yitzḥak assigns light to the righteous and joy to the upright. Apply each assignment to the group it names. -/
namespace Talmud.LightAndJoySeparate
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אף", "אני", "אומר", "לא", "הכל", "לאורה", "ולא", "הכל", "לשמחה", "צדיקים", "לאורה", "וישרים", "לשמחה", "צדיקים", "לאורה", "דכתיב", "(תהלים", "צז,", "יא)", "אור", "זרוע", "לצדיק", "ולישרים", "שמחה", "דכתיב", "ולישרי", "לב", "שמחה:"]

abbrev light (righteous _upright : Bool) := righteous
abbrev joy (_righteous upright : Bool) := upright

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (r u : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 6 = ["לא", "הכל", "לאורה", "ולא", "הכל", "לשמחה"]) ∧
    (light r u ≠ joy r u ↔ r ≠ u) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases u <;> decide

theorem consequence (r u : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 14).take 4 = ["צדיקים", "לאורה", "וישרים", "לשמחה"]) ∧
    (light true u = true ∧ joy r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases u <;> decide

end Talmud.LightAndJoySeparate
